#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
视频片段工作台（Windows / macOS / Linux）
依赖：Python 3.10+、Tkinter、FFmpeg + FFprobe；打码/文字及图片格式转换需 pip install -U pillow。
预览原声：优先使用 ffplay（同 FFmpeg 目录或 PATH）；也支持可选 sounddevice。
运行：python -u video_clip_gui.py

使用流程：打开原视频 -> 播放/跳转/标记起止点或截图 -> 编辑画面裁剪框
        -> 添加多个任务 -> 批量导出至原视频目录/output。
原始文件不会被修改。全屏选择时间，支持矩形裁剪、多区域马赛克及文字。
多段合并：暂存片段 -> 确认顺序 -> 无损合并预览 -> 整体画面编辑 -> 确认导出。
裁剪记忆：自动恢复上次确认的裁剪框，支持六个自定义命名预设，跨次启动保留。
播放交互：空格播放/暂停；播放中拖进度条后自动续播，暂停中定位仍保持暂停。
全屏剪辑：共用起止点，A 暂存合并蓝色标记，D 暂存删除红色标记；点击标记选中，可移除标记。
独立的格式转换窗口支持视频/图片/混合批量，单文件默认输出到原目录，文件夹默认输出到 output 子目录；仅重名时添加 output_ 前缀。
"""

from __future__ import annotations

import base64
import io
import json
import math
import os
import queue
import shutil
import struct
import subprocess
import sys
import tempfile
import threading
import time
from dataclasses import dataclass, field, replace
from functools import lru_cache
from fractions import Fraction
from pathlib import Path
if __name__=="__main__" and sys.stdout is not None:
    print("[START] video_clip_gui v13",flush=True)

import tkinter as tk
from tkinter import ttk, filedialog, messagebox, colorchooser, simpledialog

try:
    from PIL import Image, ImageDraw, ImageFont, ImageTk, ImageOps
except ImportError:
    Image = ImageDraw = ImageFont = ImageTk = ImageOps = None


CREATE_FLAGS = getattr(subprocess, "CREATE_NO_WINDOW", 0) if os.name == "nt" else 0
PREVIEW_FPS = 12
FULLSCREEN_PREVIEW_FPS = 24
FONT = ("Microsoft YaHei UI" if os.name == "nt" else "TkDefaultFont", 10)
NAVY = "#203143"
GREEN = "#15966b"
BG = "#f1f4f7"
LOG_FILE = Path(__file__).resolve().with_suffix(".log")


def append_log(text):
    try:
        with LOG_FILE.open("a",encoding="utf-8") as handle:
            handle.write(time.strftime("%Y-%m-%d %H:%M:%S") + " " + str(text).rstrip() + "\n")
    except OSError:
        pass


# ======================== 视频和时间工具 ========================

@dataclass(frozen=True)
class VideoInfo:
    path: Path
    ffmpeg: str
    ffprobe: str
    width: int
    height: int
    duration: float
    fps: float
    audio_streams: int = 0

    @property
    def step(self):
        return 1.0 / self.fps if self.fps > 0 else 1 / 25


@dataclass
class VisualEffect:
    kind: str
    region: tuple[int,int,int,int]
    start: float | None = None   # 原视频时间；截图保持 None
    end: float | None = None
    block: int = 20
    text: str = ""
    font_size: int = 48
    color: str = "#ffffff"


@dataclass
class ClipTask:
    name: str
    start: float
    end: float | None = None
    crop: tuple[int, int, int, int] | None = None
    effects: list[VisualEffect] = field(default_factory=list)


def format_time(seconds):
    ms = max(0, round(float(seconds) * 1000))
    sec, ms = divmod(ms, 1000)
    hours, sec = divmod(sec, 3600)
    minutes, sec = divmod(sec, 60)
    return f"{hours:02d}:{minutes:02d}:{sec:02d}.{ms:03d}"


def parse_time(value):
    parts = str(value).strip().split(":")
    if not 1 <= len(parts) <= 3:
        raise ValueError("请输入秒数、MM:SS 或 HH:MM:SS.mmm")
    result = 0.0
    for i, part in enumerate(parts):
        number = float(part)
        if (not math.isfinite(number) or number < 0
                or (i and number >= 60)
                or (i != len(parts) - 1 and not number.is_integer())):
            raise ValueError("时间格式错误")
        result = result * 60 + number
    return result


def auto_name(info, start, end=None):
    name = f"{info.path.stem}_{format_time(start).replace(':', '-')}"
    if end is not None:
        name += "_" + format_time(end).replace(":", "-")
    return name


def resolve_tools(ffmpeg_path):
    configured = str(ffmpeg_path).strip().strip('"') or "ffmpeg"
    ffmpeg = shutil.which(configured)
    if not ffmpeg:
        raise FileNotFoundError("找不到 FFmpeg，请在工具栏指定 ffmpeg.exe 或加入 PATH。")
    sibling = Path(ffmpeg).with_name("ffprobe.exe" if os.name == "nt" else "ffprobe")
    ffprobe = str(sibling) if sibling.is_file() else shutil.which("ffprobe")
    if not ffprobe:
        raise FileNotFoundError("找不到 FFprobe，请将 ffprobe.exe 与 ffmpeg.exe 放在同一目录。")
    return ffmpeg, ffprobe


def run_capture(command, timeout=60):
    p = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
                       creationflags=CREATE_FLAGS, timeout=timeout)
    if p.returncode:
        raise RuntimeError(p.stderr.decode("utf-8", errors="replace").strip()
                           or f"FFmpeg / FFprobe 退出码：{p.returncode}")
    return p.stdout


def png_size(data):
    if len(data) < 24 or data[:8] != b"\x89PNG\r\n\x1a\n" or data[12:16] != b"IHDR":
        raise RuntimeError("未成功解码视频画面")
    return struct.unpack(">II", data[16:24])


def fit_size(width, height, max_width, max_height, allow_upscale=False):
    factor = min(max_width / width, max_height / height)
    if not allow_upscale: factor=min(1.0,factor)
    return max(1, round(width * factor)), max(1, round(height * factor))


def frame_png(ffmpeg, path, position, size=None):
    cmd = [ffmpeg, "-hide_banner", "-loglevel", "error", "-nostdin",
           "-ss", f"{position:.6f}", "-i", str(path), "-map", "0:v:0",
           "-frames:v", "1", "-an"]
    if size:
        cmd += ["-vf", f"scale={size[0]}:{size[1]}:flags=bilinear"]
    cmd += ["-c:v", "png", "-threads", "1", "-compression_level", "1",
            "-f", "image2pipe", "pipe:1"]
    png = run_capture(cmd, timeout=45)
    png_size(png)
    return png


def probe_video(path, ffmpeg_path="ffmpeg"):
    source = Path(path).expanduser().resolve()
    if not source.is_file():
        raise FileNotFoundError(f"视频不存在：{source}")
    ffmpeg, ffprobe = resolve_tools(ffmpeg_path)
    raw = run_capture([ffprobe, "-v", "error",
                       "-show_streams", "-show_format", "-of", "json", str(source)])
    data = json.loads(raw)
    streams=data.get("streams",[])
    video_streams=[s for s in streams if s.get("codec_type")=="video"]
    if not video_streams:
        raise RuntimeError("输入文件没有视频流。")
    stream=video_streams[0]
    audio_streams=sum(1 for s in streams if s.get("codec_type")=="audio")
    duration = 0.0
    for val in (stream.get("duration"), data.get("format", {}).get("duration")):
        try:
            candidate = float(val)
            if math.isfinite(candidate) and candidate > 0:
                duration = candidate
                break
        except (ValueError, TypeError):
            pass
    if duration <= 0:
        raise RuntimeError("无法获取视频时长，暂不支持无固定时长的直播流。")
    fps = 0.0
    for val in (stream.get("avg_frame_rate"), stream.get("r_frame_rate")):
        try:
            candidate = float(Fraction(val))
            if math.isfinite(candidate) and candidate > 0:
                fps = candidate
                break
        except (ValueError, TypeError, ZeroDivisionError):
            pass
    if fps <= 0:
        fps = 25.0
    # 以实际解码后画面尺寸为准，兼容带旋转信息的手机视频。
    width, height = png_size(frame_png(ffmpeg, source, 0))
    return VideoInfo(source, ffmpeg, ffprobe, width, height, duration, fps, audio_streams)


def validate_task(task, info):
    if not math.isfinite(task.start) or not 0 <= task.start < info.duration:
        raise ValueError("起始时间/截图时间必须在视频时长内。")
    if task.end is not None:
        if not math.isfinite(task.end) or not task.start < task.end <= info.duration + 1e-6:
            raise ValueError("结束时间必须大于开始时间且不超过视频时长。")
    if task.crop is not None:
        normalize_crop(task.crop, (info.width, info.height))
    for effect in task.effects:
        validate_effect(effect,task,info)


def output_name(task, info, extension):
    name = task.name.strip() or auto_name(info, task.start, task.end)
    if name.lower().endswith((".gif", ".mp4", ".jpg", ".jpeg", ".png")):
        name = name.rsplit(".", 1)[0]
    if (not name or name in (".", "..") or name[-1] in (" ", ".")
            or any(c in name for c in '/\\<>:"|?*') or any(ord(c) < 32 for c in name)):
        raise ValueError(f"无效的文件名：{name!r}")
    reserved = {"CON", "PRN", "AUX", "NUL"} | {f"COM{i}" for i in range(1, 10)} | {f"LPT{i}" for i in range(1, 10)}
    if name.split(".")[0].upper() in reserved:
        raise ValueError(f"Windows 保留文件名：{name!r}")
    return name + "." + extension


# ======================== 矩形裁剪工具 ========================

def normalize_crop(region, source_size):
    if not isinstance(region, (list, tuple)) or len(region) != 4:
        raise ValueError("裁剪区域必须是 x, y, 宽, 高。")
    if not all(isinstance(x, (float, int)) and math.isfinite(x) for x in region):
        raise ValueError("裁剪坐标无效。")
    x, y, w, h = region
    sw, sh = source_size
    if min(x, y) < 0 or min(w, h) <= 0 or x + w > sw + 1e-6 or y + h > sh + 1e-6:
        raise ValueError("裁剪区域超出原视频。")
    eps = 1e-7
    left, top = math.floor((x + eps) / 2) * 2, math.floor((y + eps) / 2) * 2
    right = min(sw // 2 * 2, math.ceil((x+w-eps) / 2) * 2)
    bottom = min(sh // 2 * 2, math.ceil((y+h-eps) / 2) * 2)
    if right - left < 2 or bottom - top < 2:
        raise ValueError("裁剪尺寸太小。")
    return left, top, right-left, bottom-top



# 裁剪记忆独立于视频任务和导出结果：只保存原画面尺寸、矩形坐标、名称。
class CropPresetStore:
    MAX_PRESETS = 6

    def __init__(self, path=None):
        if path is None:
            if os.name == "nt":
                root = Path(os.environ.get("APPDATA") or Path.home())
            else:
                root = Path(os.environ.get("XDG_CONFIG_HOME") or Path.home()/".config")
            path = root/"VideoClipWorkbench"/"crop_presets.json"
        self.path = Path(path)
        self.last = None
        self.presets = []
        self.load()

    @staticmethod
    def record(region, source_size):
        if (not isinstance(source_size, (tuple, list)) or len(source_size) != 2
                or any(type(n) is not int or n < 1 for n in source_size)):
            raise ValueError("原始画面尺寸无效。")
        size = tuple(source_size)
        region = None if region is None else normalize_crop(region, size)
        return {"size": list(size), "region": None if region is None else list(region)}

    @classmethod
    def read_record(cls, value):
        if not isinstance(value, dict) or "region" not in value:
            raise ValueError("裁剪记录无效。")
        return cls.record(value["region"], value.get("size"))

    @staticmethod
    def name(value):
        if not isinstance(value, str):
            raise ValueError("预设名称无效。")
        value = value.strip()
        if not value or len(value) > 14 or any(not c.isprintable() for c in value):
            raise ValueError("请输入 1–14 个可显示字符作为预设名称。")
        return value

    def load(self):
        self.last, self.presets = None, []
        try:
            data = json.loads(self.path.read_text(encoding="utf-8"))
            if not isinstance(data, dict) or data.get("version") != 1:
                raise ValueError("无法识别裁剪配置版本。")
        except FileNotFoundError:
            return
        except (OSError, ValueError, UnicodeError) as exc:
            append_log(f"读取裁剪记忆失败：{exc}")
            return
        if data.get("last") is not None:
            try:
                self.last = self.read_record(data["last"])
            except (ValueError, TypeError, OverflowError):
                pass
        presets = data.get("presets", [])
        if not isinstance(presets, list):
            return
        for item in presets:
            try:
                record = self.read_record(item)
                name = self.name(item.get("name"))
                if any(p["name"].casefold() == name.casefold() for p in self.presets):
                    continue
                self.presets.append(dict(record, name=name))
                if len(self.presets) >= self.MAX_PRESETS:
                    break
            except (ValueError, TypeError, OverflowError):
                continue

    @staticmethod
    def resolve(record, source_size):
        """同分辨率精确恢复坐标；跨分辨率按画面宽高比例映射，并保持合法偶数像素。"""
        if record["region"] is None:
            return None
        sw, sh = source_size
        ow, oh = record["size"]
        x, y, w, h = record["region"]
        if (sw, sh) == (ow, oh):
            return normalize_crop((x, y, w, h), source_size)
        if min(sw, sh) < 2:
            return None
        # 以两端边界映射，避免缩小分辨率时区域消失或越界。
        def axis(a, n, old, new):
            limit = new // 2 * 2
            left = max(0, min(limit-2, math.floor(a*new/old/2)*2))
            right = min(limit, max(left+2, math.ceil((a+n)*new/old/2)*2))
            return left, right-left
        nx, nw = axis(x, w, ow, sw)
        ny, nh = axis(y, h, oh, sh)
        return normalize_crop((nx, ny, nw, nh), source_size)

    def _write(self, last, presets):
        # 写入临时文件后原子替换；避免程序退出时留下截断的 JSON。
        self.path.parent.mkdir(parents=True, exist_ok=True)
        temp = None
        try:
            with tempfile.NamedTemporaryFile(mode="w", encoding="utf-8", dir=self.path.parent,
                                             prefix=".crop_", suffix=".tmp", delete=False) as f:
                temp = Path(f.name)
                json.dump({"version": 1, "last": last, "presets": presets},
                          f, ensure_ascii=False, indent=2)
            os.replace(temp, self.path)
        finally:
            if temp is not None:
                try:
                    temp.unlink(missing_ok=True)
                except OSError:
                    pass
        self.last, self.presets = last, presets

    def remember(self, region, source_size):
        self._write(self.record(region, source_size), self.presets)

    def save_preset(self, name, region, source_size):
        name = self.name(name)
        record = dict(self.record(region, source_size), name=name)
        presets = list(self.presets)
        for i, old in enumerate(presets):
            if old["name"].casefold() == name.casefold():
                presets[i] = record
                break
        else:
            if len(presets) >= self.MAX_PRESETS:
                raise ValueError("最多保存 6 个预设，请覆盖同名预设或先删除一个。")
            presets.append(record)
        self._write(self.last, presets)

    def remove_preset(self, name):
        self._write(self.last, [p for p in self.presets if p["name"] != name])


def preview_to_source(rect, preview_size, source_size):
    x1, y1, x2, y2 = rect
    pw, ph = preview_size
    sw, sh = source_size
    x1, x2 = sorted((max(0, min(pw, x1)), max(0, min(pw, x2))))
    y1, y2 = sorted((max(0, min(ph, y1)), max(0, min(ph, y2))))
    return normalize_crop((x1*sw/pw, y1*sh/ph, (x2-x1)*sw/pw, (y2-y1)*sh/ph), source_size)


def source_to_preview(region, preview_size, source_size):
    x, y, w, h = region
    pw, ph = preview_size
    sw, sh = source_size
    return x*pw/sw, y*ph/sh, (x+w)*pw/sw, (y+h)*ph/sh


def handles(rect):
    x1, y1, x2, y2 = rect
    cx, cy = (x1+x2)/2, (y1+y2)/2
    return {"nw":(x1,y1),"n":(cx,y1),"ne":(x2,y1),"w":(x1,cy),"e":(x2,cy),
            "sw":(x1,y2),"s":(cx,y2),"se":(x2,y2)}


def hit_test(rect, x, y, tolerance=9):
    x1, y1, x2, y2 = rect
    candidates = [((x-px)**2+(y-py)**2, key) for key, (px,py) in handles(rect).items()
                  if abs(x-px)<=tolerance and abs(y-py)<=tolerance]
    if candidates:
        return min(candidates)[1]
    if x1-tolerance <= x <= x2+tolerance and y1-tolerance <= y <= y2+tolerance:
        horizontal = ("w" if abs(x-x1)<=abs(x-x2) else "e") if min(abs(x-x1),abs(x-x2))<=tolerance else ""
        vertical = ("n" if abs(y-y1)<=abs(y-y2) else "s") if min(abs(y-y1),abs(y-y2))<=tolerance else ""
        if horizontal or vertical:
            return vertical+horizontal
        if x1<=x<=x2 and y1<=y<=y2:
            return "move"
    return None


def adjust_rect(rect, mode, dx, dy, size):
    x1,y1,x2,y2=rect
    pw,ph=size
    min_w,min_h=min(12,pw,x2-x1),min(12,ph,y2-y1)
    if mode=="move":
        dx=max(-x1,min(pw-x2,dx))
        dy=max(-y1,min(ph-y2,dy))
        return x1+dx,y1+dy,x2+dx,y2+dy
    if mode not in handles(rect):
        return rect
    if "w" in mode: x1=max(0,min(x2-min_w,x1+dx))
    if "e" in mode: x2=min(pw,max(x1+min_w,x2+dx))
    if "n" in mode: y1=max(0,min(y2-min_h,y1+dy))
    if "s" in mode: y2=min(ph,max(y1+min_h,y2+dy))
    return x1,y1,x2,y2


# ======================== 马赛克与文字工具 ========================

def validate_effect(effect,task,info):
    if effect.kind not in ("mosaic","text"):
        raise ValueError("不支持的画面效果。")
    normalize_crop(effect.region,(info.width,info.height))
    if task.end is None:
        if effect.start is not None or effect.end is not None:
            raise ValueError("单帧截图不需要效果时间。")
    elif (effect.start is None or effect.end is None
          or not math.isfinite(effect.start) or not math.isfinite(effect.end)
          or effect.start < task.start - 1e-6 or effect.end > task.end + 1e-6
          or effect.start >= effect.end):
        raise ValueError("效果的起止时间必须在该视频片段内，且起点小于终点。")
    if effect.kind=="mosaic" and not 2<=effect.block<=500:
        raise ValueError("马赛克颗粒须为 2～500 像素。")
    if effect.kind=="text":
        if not effect.text.strip():
            raise ValueError("请输入文字。")
        if not 8<=effect.font_size<=500:
            raise ValueError("字号须为 8～500 像素。")
        if len(effect.color)!=7 or not effect.color.startswith("#") or any(c not in "0123456789abcdefABCDEF" for c in effect.color[1:]):
            raise ValueError("文字颜色格式无效。")


def effect_active(effect,position):
    return effect.start is None or effect.start-1e-6<=position<effect.end-1e-6


@lru_cache(maxsize=1)
def default_font_file():
    candidates=[]
    if os.name=="nt":
        fonts=Path(os.environ.get("WINDIR",r"C:\Windows"))/"Fonts"
        candidates += [fonts/name for name in ("msyh.ttc","msyh.ttf","simhei.ttf","simsun.ttc","arial.ttf")]
    elif sys.platform=="darwin":
        candidates += [Path("/System/Library/Fonts")/n for n in ("PingFang.ttc","Hiragino Sans GB.ttc","STHeiti Light.ttc")]
    else:
        if shutil.which("fc-match"):
            try:
                raw=run_capture(["fc-match","-f","%{file}","sans:lang=zh"],timeout=5)
                candidates.append(Path(os.fsdecode(raw).strip()))
            except Exception: pass
        candidates += [Path("/usr/share/fonts/opentype/noto/NotoSansCJK-Regular.ttc"),
                       Path("/usr/share/fonts/truetype/dejavu/DejaVuSans.ttf")]
    for path in candidates:
        if path.is_file():
            return str(path)
    raise RuntimeError("未找到系统文字字体，请安装支持中文的字体（如微软雅黑或 Noto Sans CJK）。")


@lru_cache(maxsize=64)
def effect_font(size):
    if ImageFont is None:
        raise RuntimeError("请先运行 pip install pillow 安装文字与打码依赖。")
    return ImageFont.truetype(default_font_file(),max(1,int(size)))


def text_layer(effect,size,scale=1):
    """生成透明文字图层，自动缩小文字以适应框；字体大小用原始像素表示。"""
    w,h=max(1,int(size[0])),max(1,int(size[1]))
    image=Image.new("RGBA",(w,h),(0,0,0,0))
    draw=ImageDraw.Draw(image)
    fontsize=max(1,round(effect.font_size*scale))
    def measure(n):
        font=effect_font(n)
        stroke=max(1,round(n*.055))
        spacing=max(1,round(n*.16))
        bbox=draw.multiline_textbbox((0,0),effect.text,font=font,stroke_width=stroke,spacing=spacing)
        return font,stroke,spacing,bbox
    font,stroke,spacing,bbox=measure(fontsize)
    # 二分寻找能够放进框中的最大字号。
    if bbox[2]-bbox[0]>w or bbox[3]-bbox[1]>h:
        low,high=1,fontsize
        while low<high:
            mid=(low+high+1)//2
            _,_,_,b=measure(mid)
            if b[2]-b[0]<=w and b[3]-b[1]<=h: low=mid
            else: high=mid-1
        font,stroke,spacing,bbox=measure(low)
    draw.multiline_text((-bbox[0],-bbox[1]),effect.text,font=font,fill=effect.color,
                        stroke_width=stroke,stroke_fill="#000000",spacing=spacing)
    return image


def preview_effects(png,effects,position,source_size):
    if not effects or Image is None: return None
    active=[e for e in effects if effect_active(e,position)]
    if not active: return None
    with Image.open(io.BytesIO(png)) as original:
        image=original.convert("RGBA")
    pw,ph=image.size
    sw,sh=source_size
    for e in active:
        x1,y1,x2,y2=(round(v) for v in source_to_preview(e.region,(pw,ph),source_size))
        w,h=max(1,x2-x1),max(1,y2-y1)
        if e.kind=="mosaic":
            region=image.crop((x1,y1,x1+w,y1+h))
            nx=max(1,math.ceil(e.region[2]/e.block))
            ny=max(1,math.ceil(e.region[3]/e.block))
            region=region.resize((min(w,nx),min(h,ny)),Image.Resampling.BOX)
            image.paste(region.resize((w,h),Image.Resampling.NEAREST),(x1,y1))
        else:
            layer=text_layer(e,(w,h),min(pw/sw,ph/sh))
            image.alpha_composite(layer,(x1,y1))
    return image


def effect_filter_graph(info,task,tmp):
    """在 FFmpeg 裁剪/导出之前施加效果，坐标是原视频像素，时间转换到片段内部。"""
    graph=["[0:v]null[v0]"]
    inputs=[]
    label="v0"
    for index,e in enumerate(task.effects,1):
        x,y,w,h=normalize_crop(e.region,(info.width,info.height))
        output=f"v{index}"
        enable=""
        if task.end is not None:
            a,b=max(0,e.start-task.start),min(task.end-task.start,e.end-task.start)
            enable=f":enable='gte(t,{a:.9f})*lt(t,{b:.9f})'"
        if e.kind=="mosaic":
            small_w=max(1,math.ceil(w/e.block))
            small_h=max(1,math.ceil(h/e.block))
            graph.extend([
                f"[{label}]split=2[base{index}][part{index}]",
                f"[part{index}]crop={w}:{h}:{x}:{y}:exact=1,scale={small_w}:{small_h}:flags=area,scale={w}:{h}:flags=neighbor[mask{index}]",
                f"[base{index}][mask{index}]overlay=x={x}:y={y}:eof_action=repeat:repeatlast=1:format=auto{enable}[{output}]",
            ])
        else:
            if Image is None:
                raise RuntimeError("导出文字需要 Pillow：pip install pillow")
            layer=Path(tmp)/f"text_layer_{index}.png"
            text_layer(e,(w,h)).save(layer)
            inputs.extend(["-i",str(layer)])
            input_index=len(inputs)//2
            graph.append(f"[{label}][{input_index}:v]overlay=x={x}:y={y}:eof_action=repeat:repeatlast=1:format=auto{enable}[{output}]")
        label=output
    return inputs,graph,label


def audio_export_args(keep_audio,codec="aac",bitrate="192k"):
    """统一导出音频策略：默认明确禁用音频，勾选时映射所有原始音轨。"""
    return ["-map","0:a?","-c:a",codec,"-b:a",bitrate] if keep_audio else ["-an"]


def export_effects(info,task,temp,ext,runner,base,crop_filter,fps,width,crf,tmp,keep_audio=False):
    inputs,graph,label=effect_filter_graph(info,task,tmp)
    transforms=[]
    if crop_filter: transforms.append(crop_filter)
    if ext=="mp4": transforms.append("pad=ceil(iw/2)*2:ceil(ih/2)*2")
    if ext=="gif":
        if fps is not None: transforms.append(f"fps={fps}")
        if width is not None: transforms.append(f"scale='min({width},iw)':-1:flags=lanczos")
    graph=graph+[f"[{label}]"+(",".join(transforms) if transforms else "null")+"[edited]"]
    cmd=base+inputs+["-filter_complex_threads","1"]
    if ext in ("jpg","png"):
        options=["-c:v","mjpeg","-q:v","2"] if ext=="jpg" else ["-c:v","png"]
        runner.run(cmd+["-filter_complex",";".join(graph),"-map","[edited]","-frames:v","1",
                        "-an","-threads","1","-update","1"]+options+["-abort_on","empty_output",str(temp)])
    elif ext=="mp4":
        runner.run(cmd+["-filter_complex",";".join(graph),"-map","[edited]"]
                   +audio_export_args(keep_audio)+["-c:v","libx264","-preset","fast","-crf",str(crf),
                        "-pix_fmt","yuv420p","-movflags","+faststart","-abort_on","empty_output",str(temp)])
    else:
        palette=Path(tmp)/"palette.png"
        runner.log("GIF 1/2：生成含打码和文字的调色板")
        runner.run(cmd+["-filter_complex",";".join(graph+["[edited]palettegen[pal]"]),
                        "-map","[pal]","-an","-frames:v","1","-c:v","png","-threads","1",
                        "-update","1","-abort_on","empty_output",str(palette)])
        palette_index=len(inputs)//2+1
        runner.log("GIF 2/2：生成含打码和文字的 GIF")
        runner.run(base+inputs+["-i",str(palette),"-filter_complex_threads","1",
                         "-filter_complex",";".join(graph+[f"[edited][{palette_index}:v]paletteuse=dither=sierra2_4a[out]"]),
                         "-map","[out]","-an","-fps_mode","passthrough","-loop","0",
                         "-abort_on","empty_output",str(temp)])


# ======================== 跨平台预览（异步解码） ========================

def read_exact(stream, length):
    chunks = bytearray()
    while len(chunks) < length:
        block = stream.read(length-len(chunks))
        if not block:
            break
        chunks.extend(block)
    return bytes(chunks)


def read_png(stream):
    sig = read_exact(stream, 8)
    if not sig:
        return None
    if sig != b"\x89PNG\r\n\x1a\n":
        raise RuntimeError("预览 PNG 数据损坏")
    chunks = [sig]
    while True:
        header = read_exact(stream, 8)
        if len(header) != 8:
            raise EOFError("预览流意外结束")
        length, kind = struct.unpack(">I4s", header)
        if length > 64*1024*1024:
            raise RuntimeError("预览 PNG 数据长度异常")
        body = read_exact(stream, length+4)
        if len(body) != length+4:
            raise EOFError("预览流意外结束")
        chunks += [header, body]
        if kind == b"IEND":
            return b"".join(chunks)


def put_until(q, item, stop):
    while not stop.is_set():
        try:
            q.put(item, timeout=.12)
            return True
        except queue.Full:
            pass
    return False


class Playback:
    """后台解码固定预览帧率，有限队列防止整个长视频进入内存。"""
    def __init__(self, info, start, end, size, fps=PREVIEW_FPS):
        self.info,self.start,self.end,self.size,self.fps=info,start,end,size,fps
        self.stop_event=threading.Event()
        self.frames=queue.Queue(maxsize=3)
        self.proc=None
        self.lock=threading.Lock()
        self.thread=threading.Thread(target=self._run,daemon=True)
        self.thread.start()

    def _run(self):
        p=None
        error=None
        try:
            if self.stop_event.is_set():
                return
            w,h=self.size
            cmd=[self.info.ffmpeg,"-hide_banner","-loglevel","error","-nostdin",
                 "-ss",f"{self.start:.6f}","-t",f"{max(0,self.end-self.start):.6f}",
                 "-i",str(self.info.path),"-map","0:v:0","-an",
                 "-vf",f"fps={self.fps},scale={w}:{h}:flags=bilinear",
                 "-c:v","png","-threads","1","-compression_level","1",
                 "-f","image2pipe","pipe:1"]
            # stderr 重定向到临时文件，避免管道因大量错误日志而堵塞。
            with tempfile.TemporaryFile() as err:
                p=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=err,creationflags=CREATE_FLAGS)
                with self.lock:
                    self.proc=p
                    if self.stop_event.is_set(): p.kill()
                index=0
                while not self.stop_event.is_set():
                    png=read_png(p.stdout)
                    if png is None:
                        break
                    pos=min(self.end,self.start+index/self.fps)
                    if not put_until(self.frames,("frame",(pos,png)),self.stop_event):
                        break
                    index+=1
                p.wait()
                if p.returncode and not self.stop_event.is_set():
                    err.seek(0)
                    error=err.read().decode("utf-8",errors="replace").strip() or "预览解码失败"
        except Exception as exc:
            if not self.stop_event.is_set(): error=str(exc)
        finally:
            if p is not None:
                if p.poll() is None:
                    p.kill()
                p.wait()
                if p.stdout: p.stdout.close()
            with self.lock:
                self.proc=None
            if not self.stop_event.is_set():
                put_until(self.frames,("done",error),self.stop_event)

    def stop(self):
        self.stop_event.set()
        with self.lock:
            if self.proc is not None and self.proc.poll() is None:
                try: self.proc.kill()
                except OSError: pass


# ======================== 预览音频 ========================

def resolve_ffplay(ffmpeg):
    """先找与当前 FFmpeg 同目录的 ffplay，再查询当前 Conda / PATH。"""
    sibling=Path(ffmpeg).with_name("ffplay.exe" if os.name=="nt" else "ffplay")
    return str(sibling) if sibling.is_file() else shutil.which("ffplay")


class PreviewAudio:
    """预览音频独立于逐帧图像解码；暂停、跳转、关闭时立即停止。"""

    def __init__(self,info,start,end):
        self.info=info
        self.start=float(start)
        self.end=float(end)
        self.backend=None
        self.error=None
        self.proc=None
        self.stderr=None
        self.thread=None
        self.stop_event=threading.Event()
        self.finished=threading.Event()
        self.lock=threading.Lock()
        self.started_at=None
        self._reported=False

    def launch(self):
        if not self.info.audio_streams:
            self.error="源视频没有音轨"
            self.finished.set()
            return
        if self.end<=self.start:
            self.finished.set()
            return
        self.started_at=time.monotonic()
        ffplay=resolve_ffplay(self.info.ffmpeg)
        if ffplay:
            self.backend="ffplay"
            self.stderr=tempfile.TemporaryFile()
            cmd=[ffplay,"-hide_banner","-loglevel","error","-nostats","-nodisp","-autoexit",
                 "-vn","-sn","-ss",f"{self.start:.6f}","-t",f"{self.end-self.start:.6f}",
                 "-i",str(self.info.path)]
            try:
                self.proc=subprocess.Popen(cmd,stdin=subprocess.DEVNULL,stdout=subprocess.DEVNULL,
                                           stderr=self.stderr,creationflags=CREATE_FLAGS)
                return
            except OSError as exc:
                self.stderr.close()
                self.stderr=None
                self.proc=None
                self.error=str(exc)
        # 某些 Conda FFmpeg 包没有 ffplay：可选 sounddevice 后端，仍使用 FFmpeg 解码 PCM。
        self.backend="sounddevice"
        self.error=None
        self.thread=threading.Thread(target=self._run_pcm,daemon=True)
        self.thread.start()

    def _run_pcm(self):
        p=None
        try:
            try:import sounddevice as sd
            except ImportError as exc:
                raise RuntimeError("未找到 ffplay；可安装包含 ffplay.exe 的 FFmpeg，或执行 python -m pip install sounddevice") from exc
            if self.stop_event.is_set():return
            with tempfile.TemporaryFile() as err:
                cmd=[self.info.ffmpeg,"-hide_banner","-loglevel","error","-nostdin",
                     "-ss",f"{self.start:.6f}","-t",f"{self.end-self.start:.6f}",
                     "-i",str(self.info.path),"-map","0:a:0","-vn","-sn",
                     "-ac","2","-ar","48000","-c:a","pcm_s16le","-f","s16le","pipe:1"]
                p=subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=err,creationflags=CREATE_FLAGS)
                with self.lock:
                    self.proc=p
                    if self.stop_event.is_set():p.kill()
                with sd.RawOutputStream(samplerate=48000,channels=2,dtype="int16",blocksize=1024) as stream:
                    while not self.stop_event.is_set():
                        data=read_exact(p.stdout,4096)
                        if not data:break
                        # 2 声道 int16 每个采样帧正好 4 字节。
                        data=data[:len(data)//4*4]
                        if data:stream.write(data)
                if self.stop_event.is_set() and p.poll() is None:p.kill()
                p.wait()
                if p.returncode and not self.stop_event.is_set():
                    err.seek(0)
                    raise RuntimeError(err.read().decode("utf-8",errors="replace").strip() or "音频解码失败")
        except Exception as exc:
            if not self.stop_event.is_set():self.error=str(exc)
        finally:
            if p is not None:
                try:
                    if p.poll() is None:p.kill()
                    p.wait()
                except OSError:pass
                if p.stdout:p.stdout.close()
            with self.lock:self.proc=None
            self.finished.set()

    def status(self):
        """非阻塞检查音频后端，错误显示在播放器状态栏，而不是静默失败。"""
        if self.backend=="ffplay" and self.proc is not None and self.proc.poll() is not None:
            if not self.finished.is_set():
                if self.stderr is not None:
                    self.stderr.seek(0)
                    error=self.stderr.read().decode("utf-8",errors="replace").strip()
                    if error:self.error=error
                    self.stderr.close()
                    self.stderr=None
                if self.proc.returncode and not self.error:
                    self.error=f"ffplay 退出码 {self.proc.returncode}"
                self.finished.set()
        if self.error:
            if not self._reported and self.info.audio_streams:
                append_log("预览音频："+self.error)
                self._reported=True
            return "音频不可用："+self.error.splitlines()[0][:110]
        if self.finished.is_set():return "音频已结束"
        if self.backend:return "原声播放中"
        return "无音轨"

    def running(self):
        return bool(self.backend and not self.finished.is_set() and not self.error and not self.stop_event.is_set())

    def stop(self):
        self.stop_event.set()
        with self.lock:
            p=self.proc
            if p is not None and p.poll() is None:
                try:p.kill()
                except OSError:pass
        if self.backend=="ffplay":
            if p is not None:
                try:p.wait(timeout=.25)
                except (OSError,subprocess.TimeoutExpired):pass
            if self.stderr is not None:
                self.stderr.close()
                self.stderr=None
            self.proc=None
            self.finished.set()
        # PCM 线程会在下一块音频/解码进程退出时自行清理。


class VideoPreview(ttk.Frame):
    """可在长视频和某个待编辑片段的区间中播放、定位及逐帧浏览。"""

    def __init__(self, parent, max_size=(800,460), fullscreen=False,
                 on_position=None, playback_cap=PREVIEW_FPS,audio_var=None,
                 controls_host=None,tools_host=None,status_host=None):
        super().__init__(parent,style="Player.TFrame" if fullscreen else "TFrame")
        self.max_size=max_size
        self.fullscreen=fullscreen
        self.on_position=on_position
        self.playback_cap=playback_cap
        self.playback_fps=playback_cap
        frame_style="Player.TFrame" if fullscreen else "TFrame"
        external=controls_host is not None and tools_host is not None and status_host is not None
        button_style="Player.TButton" if fullscreen else "TButton"
        label_style="Player.TLabel" if fullscreen else "TLabel"
        self.info=None
        self.size=(max_size[0],max_size[1])
        self.lo=0.0
        self.hi=0.0
        self.position=0.0
        self.photo=None
        self.last_png=None
        self.frame_transform=None
        self.playback=None
        self.audio_var=audio_var if audio_var is not None else tk.BooleanVar(master=self,value=True)
        self.audio=None
        self._clock_origin=None
        self._pending_done=None
        self._last_paint=0.0
        self._next_paint=0.0
        self._generation=0
        self._debounce=None
        self._closed=False
        self._updating=False
        self._scrubbing=False
        self._scrub_resume=False
        self._space_down=False
        self.loading=False
        self.frame_valid=False
        self._requests=queue.Queue(maxsize=1)
        self._answers=queue.Queue()
        self._worker=threading.Thread(target=self._still_worker,daemon=True)
        self._worker.start()

        self.canvas=tk.Canvas(self,width=self.size[0],height=self.size[1],
                              bg="#080c11" if fullscreen else "#111b27",
                              highlightthickness=0,bd=0)
        self.canvas.pack(pady=(0,8),anchor="center",expand=fullscreen)
        self.image_id=self.canvas.create_image(0,0,anchor="nw")
        self.placeholder=self.canvas.create_text(self.size[0]/2,self.size[1]/2,
                                                  text="打开视频后开始预览",fill="#cad4dd",
                                                  font=(FONT[0],14))
        self.slider_var=tk.DoubleVar(value=0)
        self.slider=ttk.Scale(self,from_=0,to=1,variable=self.slider_var,command=self._slider_changed)
        if not fullscreen: self.slider.pack(fill="x",padx=4)
        # 鼠标左键直接定位到点击处，拖动过程中暂停，松手时恢复原播放状态。
        # 拦截默认 Scale 类绑定，避免左键点击轨道只移动一个微小刻度。
        self.slider.bind("<ButtonPress-1>",self._slider_press)
        self.slider.bind("<B1-Motion>",self._slider_drag)
        self.slider.bind("<ButtonRelease-1>",self._slider_release)
        bar=ttk.Frame(controls_host if external else self,style=frame_style)
        self.control_bar=bar
        if external:
            bar.pack(side="left",fill="x")
            skip_row=ttk.Frame(tools_host,style=frame_style)
            skip_row.pack(side="left",padx=(0,8))
            goto_row=ttk.Frame(tools_host,style=frame_style)
            goto_row.pack(side="left")
        else:
            bar.pack(fill="x",pady=(7,0))
            skip_row=goto_row=bar
        self.play_text=tk.StringVar(value="播放")
        self.play_btn=ttk.Button(bar,textvariable=self.play_text,command=self.toggle_play,width=8,
                                 style="Accent.TButton" if external else button_style)
        self.play_btn.pack(side="left")
        self.canvas.bind("<ButtonPress-1>",lambda e:self.canvas.focus_set(),add="+")
        for label,delta,frame in [("−1 秒",-1,False),("上一帧",-1,True),
                                  ("下一帧",1,True),("+1 秒",1,False)]:
            parent=bar if frame or not external else skip_row
            ttk.Button(parent,text=label,width=6 if external else 8,style=button_style,
                       command=lambda d=delta,f=frame:self.step_by(d,f)).pack(side="left",padx=(4,0))
        self.time_var=tk.StringVar(value="00:00:00.000")
        self.time_entry=ttk.Entry(goto_row,textvariable=self.time_var,width=15)
        self.time_entry.pack(side="left",padx=(4 if external else 9,4))
        self.time_entry.bind("<Return>",lambda e:self.go_to())
        self.time_entry.bind("<FocusIn>",lambda e:self.pause())
        ttk.Button(goto_row,text="跳转",command=self.go_to,width=6,style=button_style).pack(side="left")
        self.status=tk.StringVar(value="未加载视频")
        status_row=ttk.Frame(status_host if external else self,style=frame_style)
        if external:
            status_row.pack(side="right",fill="x",expand=True)
        else:
            status_row.pack(fill="x",pady=(6,0))
        ttk.Label(status_row,textvariable=self.status,style=label_style,
                  foreground="#a6b7c7" if fullscreen else "#64748b",
                  wraplength=max(160,min(340,self.max_size[0]//3)) if external else max(180,self.max_size[0]-260)
                  ).pack(side="left",fill="x",expand=True)
        self.audio_btn=ttk.Checkbutton(skip_row if external else status_row,text="播放原声",variable=self.audio_var,
                                       command=self.toggle_audio,style="Player.TCheckbutton" if fullscreen else "TCheckbutton",state="disabled")
        self.audio_btn.pack(side="left" if external else "right",padx=(6,0))
        if external:
            ttk.Label(bar,text="空格：播放/暂停  ←/→：逐帧",style=label_style,
                      foreground="#a6b7c7").pack(side="left",padx=(8,0))
        else:
            ttk.Label(status_row,text="空格：播放/暂停",style=label_style,
                      foreground="#a6b7c7" if fullscreen else "#64748b").pack(side="right",padx=(6,0))
        self._poll_id=self.after(15,self._poll)

    @property
    def max_seek(self):
        if not self.info: return 0
        return max(self.lo,self.hi-self.info.step)

    def load(self,info,lo=0,hi=None,position=None):
        self._scrubbing=self._scrub_resume=False
        self.pause()
        self.info=info
        self.size=fit_size(info.width,info.height,*self.max_size,allow_upscale=self.fullscreen)
        self.playback_fps=max(1,min(self.playback_cap,info.fps))
        self.lo=max(0,float(lo))
        self.hi=info.duration if hi is None else max(self.lo,min(info.duration,float(hi)))
        self.canvas.configure(width=self.size[0],height=self.size[1])
        self.canvas.coords(self.placeholder,self.size[0]/2,self.size[1]/2)
        self.canvas.itemconfigure(self.placeholder,state="hidden")
        self.slider.configure(from_=self.lo,to=max(self.lo+1e-9,self.max_seek))
        self.play_btn.configure(state="disabled" if self.hi<=self.lo else "normal")
        self.audio_btn.configure(state="normal" if info.audio_streams and self.hi>self.lo else "disabled")
        self.seek(self.lo if position is None else position,immediate=True)

    def _set_position(self,pos):
        self.position=pos
        self._updating=True
        self.slider_var.set(pos)
        self.time_var.set(format_time(pos))
        self._updating=False
        if self.on_position is not None: self.on_position(pos)

    @staticmethod
    def _space_is_input(widget):
        # 编辑文件名、时间、文字、数字及使用列表/复选框时保留控件自身的键盘行为。
        return widget.winfo_class() in {
            "Entry","TEntry","Text","Spinbox","TSpinbox","TCombobox",
            "Listbox","Treeview","Checkbutton","TCheckbutton","Radiobutton","TRadiobutton",
            "Scrollbar","TScrollbar",
        }

    def _space_press(self,event):
        if self._space_is_input(event.widget) or not self.info or self._closed:
            return None
        if self.hi<=self.lo:
            return "break"
        if not self._space_down:
            self._space_down=True
            self.toggle_play()
        return "break"

    def _space_release(self,event):
        if self._space_is_input(event.widget):
            return None
        self._space_down=False
        return "break" if self.info and not self._closed else None

    def _space_focus_out(self,event):
        self._space_down=False

    def bind_playback_keys(self,widget=None):
        """在当前播放器所属窗口绑定空格；避免按钮默认空格动作与播放快捷键同时执行。"""
        window=self.winfo_toplevel()
        widget=window if widget is None else widget
        if widget.winfo_toplevel() != window:
            return
        if not self._space_is_input(widget) and getattr(widget,"_video_space_owner",None) is not self:
            widget._video_space_owner=self
            widget.bind("<KeyPress-space>",self._space_press,add="+")
            widget.bind("<KeyRelease-space>",self._space_release,add="+")
            widget.bind("<FocusOut>",self._space_focus_out,add="+")
        for child in widget.winfo_children():
            self.bind_playback_keys(child)

    def _slider_changed(self,value):
        if not self._updating and self.info:
            self.seek(float(value))

    def _slider_press(self,event):
        if self.info:
            self.canvas.focus_set()
            self._scrubbing=False
            self.scrub(float(self.slider.get(event.x,event.y)),commit=False)
        return "break"

    def _slider_drag(self,event):
        if self.info and self._scrubbing:
            self.scrub(float(self.slider.get(event.x,event.y)),commit=False)
        return "break"

    def _slider_release(self,event):
        if self.info and self._scrubbing:
            self.scrub(float(self.slider.get(event.x,event.y)),commit=True)
        return "break"

    def scrub(self,position,commit=False):
        """统一普通进度条与全屏时间轴的定位/续播逻辑。"""
        if not self.info:
            return
        if not self._scrubbing:
            self._scrubbing=True
            self._scrub_resume=self.playback is not None
        pos=max(self.lo,min(self.max_seek,float(position)))
        # 最后一帧应停在结尾，不能自动续播导致 toggle_play 从开头重播。
        resume=commit and self._scrub_resume and pos<self.max_seek-1e-6
        self.seek(pos,immediate=commit and not resume)
        if commit:
            self._scrubbing=self._scrub_resume=False
            if resume:
                self.toggle_play()

    def seek(self,position,immediate=False):
        if not self.info: return
        self.pause()
        pos=max(self.lo,min(self.max_seek,float(position)))
        self._set_position(pos)
        self._generation+=1
        gen=self._generation
        self.loading=True
        self.frame_valid=False
        self.status.set("定位画面中……")
        if self._debounce:
            self.after_cancel(self._debounce)
            self._debounce=None
        def submit():
            self._debounce=None
            if self._closed: return
            try: self._requests.get_nowait()
            except queue.Empty: pass
            self._requests.put_nowait((gen,self.info,pos,self.size))
        if immediate: submit()
        else: self._debounce=self.after(120,submit)

    def go_to(self):
        if not self.info: return
        try: self.seek(parse_time(self.time_var.get()),immediate=True)
        except ValueError as exc: messagebox.showwarning("时间格式",str(exc),parent=self)

    def step_by(self,delta,is_frame=False):
        if self.info:
            self.seek(self.position+delta*(self.info.step if is_frame else 1),immediate=True)

    def _still_worker(self):
        while True:
            req=self._requests.get()
            if req is None: return
            gen,info,pos,size=req
            try:
                png=frame_png(info.ffmpeg,info.path,pos,size)
                self._answers.put((gen,pos,png,None))
            except Exception as exc:
                self._answers.put((gen,pos,None,str(exc)))

    def _show_png(self,png):
        self.last_png=png
        image=self.frame_transform(png) if self.frame_transform else None
        self.photo=(ImageTk.PhotoImage(image,master=self.canvas) if image is not None else
                    tk.PhotoImage(master=self.canvas,data=base64.b64encode(png).decode("ascii"),format="png"))
        self.canvas.itemconfigure(self.image_id,image=self.photo)
        self.canvas.itemconfigure(self.placeholder,state="hidden")
        self.canvas.tag_raise("crop_overlay")

    def _poll(self):
        if self._closed: return
        while True:
            try: gen,pos,png,error=self._answers.get_nowait()
            except queue.Empty: break
            if gen==self._generation and self.playback is None:
                self.loading=False
                if error: self.status.set(f"预览失败：{error[:150]}")
                else:
                    try:
                        self._show_png(png)
                        self.frame_valid=True
                        self.status.set(f"当前位置 {format_time(pos)}" + (" · 有音轨" if self.info.audio_streams else " · 无音轨"))
                    except tk.TclError as exc:
                        self.frame_valid=False
                        self.status.set(f"显示预览失败：{exc}")
        if self.playback and time.monotonic()>=self._next_paint:
            self._paint_playback()
        self._poll_id=self.after(15,self._poll)

    def _paint_playback(self):
        pb=self.playback
        if pb is None:return
        if self._pending_done is not None:
            kind,value=self._pending_done
            self._pending_done=None
        else:
            try:kind,value=pb.frames.get_nowait()
            except queue.Empty:return
        if kind=="done":
            self.pause()
            if value:self.status.set(f"播放失败：{value[:140]}")
            else:self.status.set("预览播放结束")
            return
        pos,png=value
        period=1/self.playback_fps
        now=time.monotonic()
        # 有声播放优先保持实时速度；设备较慢时跳过落后画面，而非让音频越来越超前。
        audio_status=self.audio.status() if self.audio else ""
        audio_running=self.audio is not None and self.audio.running()
        if audio_running and self._clock_origin is not None:
            wanted=pb.start+now-self._clock_origin
            for _ in range(12):
                if pos+period*1.5>=wanted:break
                try:k,v=pb.frames.get_nowait()
                except queue.Empty:break
                if k=="done":
                    self._pending_done=(k,v)
                    break
                pos,png=v
        try:
            self._set_position(min(pos,self.max_seek))
            self._show_png(png)
            self.loading=False
            self.frame_valid=True
            now=time.monotonic()
            if self._clock_origin is None:
                self._clock_origin=now-(pos-pb.start)
                if self.audio_var.get() and self.info.audio_streams:
                    self.audio=PreviewAudio(self.info,pos,self.hi)
                    self.audio.launch()
                    audio_status=self.audio.status()
                    audio_running=self.audio.running()
            if self.audio:
                audio_status=self.audio.status()
                audio_running=self.audio.running()
            elif not self.info.audio_streams:audio_status="源视频无音轨"
            else:audio_status="已静音"
            self.status.set("预览播放中 · "+audio_status)
            self._last_paint=now
            if audio_running:
                self._next_paint=max(now,self._clock_origin+pos-pb.start+period)
            else:
                self._next_paint=(max(self._next_paint+period,now-period*.25)
                                  if self._next_paint else now+period)
        except Exception as exc:
            self.pause()
            self.frame_valid=False
            self.status.set(f"显示预览失败：{exc}")

    def toggle_audio(self):
        # 改变静音状态时从当前画面重新启动，避免两个音频进程叠加。
        if self.playback:
            self.pause()
            self.toggle_play()

    def toggle_play(self):
        if not self.info or self.hi<=self.lo: return
        if self._scrubbing:
            # 拖动尚未结束时，空格只切换松手后是否续播。
            self._scrub_resume=not self._scrub_resume
            return
        if self.playback:
            # 暂停后用准确时间点重新取帧，而不是停留在低帧率播放的采样画面。
            pos=self.position
            self.pause()
            self.seek(pos,immediate=True)
            return
        self._generation+=1
        if self._debounce:
            self.after_cancel(self._debounce)
            self._debounce=None
        start=self.position
        if start>=self.max_seek-1e-6: start=self.lo
        self.playback=Playback(self.info,start,self.hi,self.size,fps=self.playback_fps)
        self._clock_origin=None
        self._pending_done=None
        self.play_text.set("暂停")
        self.status.set("准备播放……")
        self._last_paint=0
        self._next_paint=0

    def pause(self):
        if self.audio is not None:
            self.audio.stop()
            self.audio=None
        self._clock_origin=None
        self._pending_done=None
        if self.playback:
            self.playback.stop()
            self.playback=None
            self.play_text.set("播放")
            self.status.set(f"已暂停 {format_time(self.position)}")

    def shutdown(self):
        self._scrubbing=self._scrub_resume=False
        self.pause()
        self._closed=True
        for token in (self._poll_id,self._debounce):
            if token:
                try: self.after_cancel(token)
                except tk.TclError: pass
        try: self._requests.get_nowait()
        except queue.Empty: pass
        try: self._requests.put_nowait(None)
        except queue.Full: pass


# ======================== 全屏时间选择模式 ========================

def timeline_x(seconds,duration,width,margin=18):
    span=max(1,width-2*margin)
    fraction=max(0,min(1,seconds/max(duration,1e-9)))
    return margin+fraction*span


def timeline_time(x,duration,width,margin=18):
    span=max(1,width-2*margin)
    return max(0,min(1,(x-margin)/span))*duration


def clamp_range_mark(which,position,start,end,duration,step):
    """不允许拖动时间范围的把手时把开始、结束点交叉。"""
    position=max(0,min(duration,position))
    step=min(max(step,0.000001),duration)
    if which=="in":
        return min(position,max(0,min(duration,end)-step))
    return max(position,min(duration,max(0,start)+step))


def split_delete_ranges(duration, ranges):
    """返回规范化删除区间及其补集，保留部分始终按原视频时间排序。"""
    if not math.isfinite(duration) or duration<=0:
        raise ValueError("视频时长无效。")
    eps=1e-7
    ordered=[]
    for start,end in ranges:
        if not (math.isfinite(start) and math.isfinite(end)
                and -eps<=start<end<=duration+1e-6):
            raise ValueError("删除区间必须位于视频内，结束时间须大于开始时间。")
        start,end=max(0.,start),min(duration,end)
        if end-start>eps:
            ordered.append((start,end))
    deleted=[]
    for start,end in sorted(ordered):
        if deleted and start<=deleted[-1][1]+eps:
            deleted[-1]=(deleted[-1][0],max(end,deleted[-1][1]))
        else:
            deleted.append((start,end))
    kept=[]
    cursor=0.
    for start,end in deleted:
        if start-cursor>eps:
            kept.append((cursor,start))
        cursor=end
    if duration-cursor>eps:
        kept.append((cursor,duration))
    return deleted,kept


def deletion_tasks(info,ranges):
    """只生成时间裁剪任务；不继承已有片段各自的画面裁剪/打码/文字。"""
    deleted,kept=split_delete_ranges(info.duration,ranges)
    if not deleted:
        raise ValueError("请先添加至少一个要剪掉的区间。")
    if not kept:
        raise ValueError("删除区间已覆盖整个视频，请缩短或撤销部分区间。")
    tasks=[ClipTask(auto_name(info,start,end),start,end) for start,end in kept]
    for task in tasks:
        validate_task(task,info)
    return tasks


def timeline_hit_range(ranges,x,duration,width,current=None):
    """按绘制的像素范围命中；重叠区间再次点击时循环选择各个原始标记。"""
    right=max(19,width-18)
    hits=[]
    for i,(a,b) in enumerate(ranges):
        x1=timeline_x(a,duration,width)
        x2=min(right,max(x1+2,timeline_x(b,duration,width)))
        if x1-2<=x<=x2+2:
            hits.append(i)
    if not hits:
        return None
    return hits[(hits.index(current)-1)%len(hits)] if current in hits else hits[-1]


def fullscreen_preview_budget(screen_width,screen_height,header_height,dock_height,timeline_height):
    """按 Tk 实际请求的控件高度预留底部空间，避免视频挤掉播放按钮。"""
    return max(1,screen_width-28),max(1,screen_height-header_height-dock_height-timeline_height-20)


class RangeTimeline(tk.Canvas):
    """全屏时间轴：播放头、IN/OUT、可点击选中的蓝色合并/红色删除标记。"""
    TRACKS=(("merge",44,59,"#4c91e8","#9ac7ff"),("delete",62,77,"#c53f4f","#ff9a9f"))

    def __init__(self,parent,on_seek,on_mark,on_select=None):
        super().__init__(parent,height=98,bg="#131b25",highlightthickness=0,bd=0)
        self.on_seek=on_seek
        self.on_mark=on_mark
        self.on_select=on_select
        self.duration=1.0
        self.position=0.0
        self.start=0.0
        self.end=1.0
        self.saved_ranges=[]
        self.deleted_ranges=[]
        self.selected=None
        self.mode=None
        self.bind("<Configure>",lambda e:self.redraw())
        self.bind("<ButtonPress-1>",self.press)
        self.bind("<B1-Motion>",self.drag)
        self.bind("<ButtonRelease-1>",self.release)

    def update_times(self,position,start,end,duration,saved_ranges=None,deleted_ranges=None,selected=None):
        self.duration=max(.000001,duration)
        self.position=max(0,min(self.duration,position))
        self.start=max(0,min(self.duration,start))
        self.end=max(0,min(self.duration,end))
        if saved_ranges is not None:self.saved_ranges=list(saved_ranges)
        if deleted_ranges is not None:self.deleted_ranges=list(deleted_ranges)
        self.selected=selected
        self.redraw()

    def redraw(self):
        self.delete("all")
        w=max(40,self.winfo_width())
        left,right=18,max(19,w-18)
        sx,ex=timeline_x(self.start,self.duration,w),timeline_x(self.end,self.duration,w)
        px=timeline_x(self.position,self.duration,w)
        self.create_rectangle(left,26,right,37,fill="#394a5c",outline="")
        if self.end>self.start:
            self.create_rectangle(sx,26,ex,37,fill="#28ae82",outline="")
        self.create_line(left,32,px,32,fill="#86b3ce",width=2)
        for mark,x,color in (("IN",sx,"#50e6a8"),("OUT",ex,"#50e6a8")):
            # 边界重合时仍能在上方拖动标记；标记文本保持在画布内。
            self.create_line(x,16,x,40,fill=color,width=2)
            self.create_polygon(x-7,17,x+7,17,x,26,fill=color,outline="")
            text_x=max(18,min(w-18,x))
            self.create_text(text_x,9,text=mark,fill=color,font=(FONT[0],9,"bold"))
        self.create_line(px,21,px,42,fill="#ffffff",width=2)
        self.create_oval(px-4,27,px+4,35,fill="#ffffff",outline="")
        # 点击彩色条选择原始暂存标记，选中时描白边。删除轨道不合并显示，
        # 保留重叠标记的独立身份，导出时才计算区间并集。
        for kind,y1,y2,color,outline in self.TRACKS:
            ranges=self.saved_ranges if kind=="merge" else self.deleted_ranges
            self.create_rectangle(left,y1,right,y2,fill="#273645",outline="")
            order=list(range(len(ranges)))
            chosen=self.selected[1] if self.selected and self.selected[0]==kind else None
            if chosen in order:
                order.remove(chosen)
                order.append(chosen)
            for i in order:
                a,b=ranges[i]
                x1=timeline_x(a,self.duration,w)
                x2=min(right,max(x1+2,timeline_x(b,self.duration,w)))
                selected=i==chosen
                self.create_rectangle(x1,y1,x2,y2,fill=color,
                                      outline="#ffffff" if selected else outline,width=2 if selected else 1)
                if x2-x1>=18:
                    self.create_text((x1+x2)/2,(y1+y2)/2,text=str(i+1),
                                     fill="#ffffff",font=(FONT[0],8,"bold"))
        for i in range(5):
            value=self.duration*i/4
            x=timeline_x(value,self.duration,w)
            self.create_line(x,80,x,83,fill="#6b8196")
            anchor="w" if i==0 else "e" if i==4 else "center"
            self.create_text(x,90,text=format_time(value).split(".")[0],fill="#acbdcb",
                             anchor=anchor,font=(FONT[0],8))

    def press(self,event):
        self.focus_set()
        w=max(40,self.winfo_width())
        for kind,y1,y2,_,_ in self.TRACKS:
            if y1<=event.y<=y2:
                ranges=self.saved_ranges if kind=="merge" else self.deleted_ranges
                current=self.selected[1] if self.selected and self.selected[0]==kind else None
                index=timeline_hit_range(ranges,event.x,self.duration,w,current)
                self.mode=None
                if self.on_select is not None:
                    self.on_select((kind,index) if index is not None else None)
                return
        sx=timeline_x(self.start,self.duration,w)
        ex=timeline_x(self.end,self.duration,w)
        candidates=[(abs(event.x-sx),"in"),(abs(event.x-ex),"out")]
        distance,mode=min(candidates)
        # 仅时间轴上方的绿色 IN/OUT 把手用于改范围，进度条始终用于定位。
        self.mode=mode if event.y<=25 and distance<=12 else "seek"
        self._apply(event,False)

    def _apply(self,event,commit):
        if not self.mode: return
        p=timeline_time(event.x,self.duration,max(40,self.winfo_width()))
        if self.mode=="seek":
            self.on_seek(p,commit)
        else:
            self.on_mark(self.mode,p,commit)

    def drag(self,event):
        self._apply(event,False)

    def release(self,event):
        self._apply(event,True)
        self.mode=None


class FullscreenPlayer(tk.Toplevel):
    """独立全屏播放器，与主窗口共享开始、结束时间，不改变导出内容。"""

    def __init__(self,app,position,playing=False):
        super().__init__(app.root)
        self.withdraw()
        self.app=app
        self.info=app.info
        self.final_position=position
        self.action=None
        self._closed=False
        self._traces=[]
        self.stash_label=tk.StringVar(master=self,value="")
        self.delete_label=tk.StringVar(master=self,value="")
        self.selected_label=tk.StringVar(master=self,value="点击蓝色或红色区间选中")
        self.selected_mark=None
        sw,sh=self.winfo_screenwidth(),self.winfo_screenheight()
        self.title("全屏时间选择 · 选段 / 截图")
        self.configure(bg="#131b25")
        self.transient(app.root)

        header=ttk.Frame(self,style="Player.TFrame",padding=(16,8))
        header.pack(fill="x",side="top")
        ttk.Label(header,text=self.info.path.name,style="Player.TLabel",
                  font=(FONT[0],12,"bold")).pack(side="left")
        ttk.Label(header,text=f"   {self.info.width}×{self.info.height}  |  {self.info.fps:.3f} FPS  |  {format_time(self.info.duration)}",
                  style="Player.TLabel",foreground="#a6b7c7").pack(side="left")
        ttk.Button(header,text="退出全屏  Esc / F11",style="Player.TButton",
                   command=self.close).pack(side="right")

        dock=ttk.Frame(self,style="Player.TFrame",padding=(16,8))
        dock.pack(side="bottom",fill="x")
        play_row=ttk.Frame(dock,style="Player.TFrame")
        play_row.pack(fill="x",pady=(0,4))
        play_row.columnconfigure(0,weight=1)
        primary=ttk.Frame(play_row,style="Player.TFrame")
        primary.grid(row=0,column=0,sticky="w")
        auxiliary=ttk.Frame(play_row,style="Player.TFrame")
        auxiliary.grid(row=0,column=1,sticky="e")
        summary=ttk.Frame(dock,style="Player.TFrame")
        summary.pack(fill="x",pady=(0,4))
        self.range_label=tk.StringVar(master=self,value="")
        ttk.Label(summary,textvariable=self.range_label,style="Player.TLabel",
                  font=(FONT[0],10,"bold")).pack(side="left")
        actions=ttk.Frame(dock,style="Player.TFrame")
        actions.pack(fill="x")
        ttk.Label(actions,text="开始",style="Player.TLabel").pack(side="left",padx=(0,5))
        ttk.Entry(actions,textvariable=app.in_var,width=15).pack(side="left",padx=(0,6))
        ttk.Button(actions,text="设起点 (I)",style="Player.TButton",command=lambda:self.mark("in")).pack(side="left")
        ttk.Label(actions,text="   结束",style="Player.TLabel").pack(side="left",padx=(0,5))
        ttk.Entry(actions,textvariable=app.out_var,width=15).pack(side="left",padx=(0,6))
        ttk.Button(actions,text="设终点 (O)",style="Player.TButton",command=lambda:self.mark("out")).pack(side="left")
        ttk.Button(actions,text="选此片段并编辑",style="Accent.TButton",command=self.add_clip).pack(side="right")
        ttk.Button(actions,text="选当前帧并编辑",style="Player.TButton",command=self.add_snapshot).pack(side="right",padx=8)

        # 两个收藏动作同时存在，不切换模式，也不显示文本列表。
        operations=ttk.Frame(dock,style="Player.TFrame")
        operations.pack(fill="x",pady=(5,0))
        merge_ops=ttk.Frame(operations,style="Player.TFrame")
        merge_ops.pack(side="left")
        ttk.Button(merge_ops,text="暂存合并 (A)",style="Player.TButton",command=self.stash_clip).pack(side="left")
        self.merge_saved_btn=ttk.Button(merge_ops,text="合并并编辑…",style="Accent.TButton",command=self.merge_saved)
        self.merge_saved_btn.pack(side="left",padx=(4,0))
        delete_ops=ttk.Frame(operations,style="Player.TFrame")
        delete_ops.pack(side="right")
        ttk.Button(delete_ops,text="暂存删除 (D)",style="Player.TButton",command=self.stash_removal).pack(side="left")
        self.remove_saved_btn=ttk.Button(delete_ops,text="剪掉并编辑…",style="Accent.TButton",command=self.remove_saved)
        self.remove_saved_btn.pack(side="left",padx=(4,0))
        selection_row=ttk.Frame(dock,style="Player.TFrame")
        selection_row.pack(fill="x",pady=(5,0))
        self.remove_mark_btn=ttk.Button(selection_row,text="移除选中标记 (Del)",style="Player.TButton",
                                        command=self.remove_selected_marker,state="disabled")
        self.remove_mark_btn.pack(side="right")
        ttk.Label(selection_row,textvariable=self.stash_label,style="Player.TLabel",foreground="#acd0ff").pack(side="left")
        ttk.Label(selection_row,textvariable=self.delete_label,style="Player.TLabel",foreground="#ffb8bd").pack(side="left",padx=8)
        ttk.Label(selection_row,textvariable=self.selected_label,style="Player.TLabel",
                  foreground="#e4e9ef").pack(side="left",padx=5)

        self.preview=VideoPreview(
            self,max_size=(max(1,sw-28),max(1,sh//2)),fullscreen=True,
            on_position=lambda pos:self.refresh_timeline(),
            playback_cap=FULLSCREEN_PREVIEW_FPS,audio_var=app.audio_var,
            controls_host=primary,tools_host=auxiliary,status_host=summary,
        )
        self.preview.pack(fill="both",expand=True,padx=14)
        self.timeline=RangeTimeline(self.preview,self.seek,self.drag_mark,self.select_marker)
        # 时间轴先占用底部空间；即使屏幕高度很小，视频也不会挤掉控件。
        self.timeline.pack(side="bottom",fill="x",before=self.preview.canvas)
        self.update_idletasks()
        # 右侧辅助按钮以实测宽度自适应；窄屏时换到下一行，避免被截去。
        if play_row.winfo_reqwidth()>sw-32:
            auxiliary.grid_configure(row=1,column=0,columnspan=2,sticky="w",pady=(3,0))
            if auxiliary.winfo_reqwidth()>sw-32:
                for group in auxiliary.winfo_children():
                    group.pack_forget()
                    group.pack(side="top",anchor="w",pady=(0,2))
            self.update_idletasks()
        self.preview.max_size=fullscreen_preview_budget(sw,sh,header.winfo_reqheight(),
                                                          dock.winfo_reqheight(),self.timeline.winfo_reqheight())
        self.preview.load(self.info,position=position)
        self._traces=[
            (app.in_var,app.in_var.trace_add("write",lambda *_:self.refresh_timeline())),
            (app.out_var,app.out_var.trace_add("write",lambda *_:self.refresh_timeline())),
        ]
        self.refresh_timeline()

        self.protocol("WM_DELETE_WINDOW",self.close)
        self.bind("<Escape>",lambda e:self.close())
        self.bind("<F11>",lambda e:self.close())
        self.preview.bind_playback_keys(self)
        self.bind("<Left>",lambda e:self.key(e,lambda:self.preview.step_by(-1,True)))
        self.bind("<Right>",lambda e:self.key(e,lambda:self.preview.step_by(1,True)))
        self.bind("<Shift-Left>",lambda e:self.key(e,lambda:self.preview.step_by(-1,False)))
        self.bind("<Shift-Right>",lambda e:self.key(e,lambda:self.preview.step_by(1,False)))
        for sequence,which in (("<KeyPress-i>","in"),("<KeyPress-I>","in"),
                               ("<KeyPress-o>","out"),("<KeyPress-O>","out")):
            self.bind(sequence,lambda e,w=which:self.key(e,lambda:self.mark(w)))
        for sequence in ("<KeyPress-a>","<KeyPress-A>"):
            self.bind(sequence,lambda e:self.key(e,self.stash_clip))
        for sequence in ("<KeyPress-d>","<KeyPress-D>"):
            self.bind(sequence,lambda e:self.key(e,self.stash_removal))
        self.bind("<Delete>",lambda e:self.key(e,self.remove_selected_marker))
        self.preview.canvas.bind("<Double-Button-1>",lambda e:self.close())
        self.deiconify()
        try:
            self.attributes("-fullscreen",True)
        except tk.TclError:
            self.geometry(f"{sw}x{sh}+0+0")
        self.update_idletasks()
        self.lift()
        try:self.grab_set()
        except tk.TclError:pass
        self.preview.canvas.focus_set()
        if playing:self.after(100,self.preview.toggle_play)

    def key(self,event,fn):
        if isinstance(event.widget,(tk.Entry,ttk.Entry,tk.Text)):
            return None
        fn()
        return "break"

    def get_range(self):
        try:
            start,end=self.app.marked_range()
            return start,end
        except ValueError:
            return None

    def current_ranges(self,kind):
        if kind=="merge":
            return [(t.start,t.end) for t in self.app.tasks if t.end is not None]
        return list(self.app.removal_ranges)

    def select_marker(self,selection):
        self.selected_mark=selection
        if selection is not None:
            self.preview.pause()
        self.refresh_timeline()

    def remove_selected_marker(self):
        if self.selected_mark is None:
            return
        self.preview.pause()
        kind,index=self.selected_mark
        if kind=="merge":
            task_indices=[i for i,t in enumerate(self.app.tasks) if t.end is not None]
            if 0<=index<len(task_indices):
                actual=task_indices[index]
                task=self.app.tasks.pop(actual)
                self.app.refresh_tasks(min(actual,len(self.app.tasks)-1))
                self.app.log(f"移除合并标记：{format_time(task.start)} – {format_time(task.end)}")
        elif kind=="delete" and 0<=index<len(self.app.removal_ranges):
            start,end=self.app.removal_ranges.pop(index)
            self.app.log(f"移除删除标记：{format_time(start)} – {format_time(end)}")
        self.selected_mark=None
        self.refresh_timeline()
        self.preview.canvas.focus_set()

    def refresh_timeline(self):
        if self._closed or not hasattr(self,"timeline"): return
        times=self.get_range()
        if times is None:
            self.range_label.set("请选择或输入有效的起止时间")
            start,end=0,0
        else:
            start,end=times
            duration=max(0,end-start)
            self.range_label.set(f"已选范围  {format_time(start)}  —  {format_time(end)}    |    片段时长 {format_time(duration)}    |    当前帧约 {round(self.preview.position*self.info.fps)+1}")
        saved=self.current_ranges("merge")
        raw_deleted=self.current_ranges("delete")
        _,kept=split_delete_ranges(self.info.duration,raw_deleted)
        if self.selected_mark:
            kind,index=self.selected_mark
            ranges=saved if kind=="merge" else raw_deleted
            if not 0<=index<len(ranges):
                self.selected_mark=None
        self.timeline.update_times(self.preview.position,start,end,self.info.duration,
                                   saved_ranges=saved,deleted_ranges=raw_deleted,selected=self.selected_mark)
        self.stash_label.set(f"蓝：合并 {len(saved)} 段")
        self.delete_label.set(f"红：删除 {len(raw_deleted)} 段 · 剩余 {format_time(sum(b-a for a,b in kept))}")
        if self.selected_mark:
            kind,index=self.selected_mark
            a,b=(saved if kind=="merge" else raw_deleted)[index]
            self.selected_label.set(f"选中{'合并' if kind=='merge' else '删除'} #{index+1} · {format_time(a)} - {format_time(b)}")
        else:
            self.selected_label.set("点击彩色区间选中")
        self.remove_mark_btn.configure(state="normal" if self.selected_mark else "disabled")
        self.merge_saved_btn.configure(state="normal" if len(saved)>=2 else "disabled")
        self.remove_saved_btn.configure(state="normal" if raw_deleted and kept else "disabled")

    def stash_clip(self):
        self.preview.pause()
        task=self.app.stash_current_clip(parent=self)
        if task is not None:
            self.selected_mark=("merge",len(self.current_ranges("merge"))-1)
            self.refresh_timeline()
            self.preview.canvas.focus_set()

    def stash_removal(self):
        self.preview.pause()
        try:
            start,end=self.app.marked_range()
            validate_task(ClipTask("",start,end),self.info)
            candidate=self.app.removal_ranges+[(start,min(self.info.duration,end))]
            deleted,kept=split_delete_ranges(self.info.duration,candidate)
            previous,_=split_delete_ranges(self.info.duration,self.app.removal_ranges)
            if not kept:
                raise ValueError("这样会删除整个视频，请缩短当前范围。")
            if previous==deleted:
                raise ValueError("该区间已在删除列表中。")
        except ValueError as exc:
            messagebox.showwarning("暂存入删除列表",str(exc),parent=self)
            return
        self.app.removal_ranges[:]=candidate
        self.selected_mark=("delete",len(candidate)-1)
        self.refresh_timeline()
        self.preview.canvas.focus_set()

    def remove_saved(self):
        self.preview.pause()
        try:
            deletion_tasks(self.info,self.app.removal_ranges)
        except ValueError as exc:
            messagebox.showwarning("剪掉区间",str(exc),parent=self)
            return
        self.close("delete")

    def merge_saved(self):
        self.preview.pause()
        if sum(t.end is not None for t in self.app.tasks)<2:
            messagebox.showinfo("合并多个片段","请先暂存至少两段视频。",parent=self)
            return
        self.close("merge")

    def seek(self,pos,commit):
        # 恒定帧率视频按原视频帧间隔吸附，而不是按预览播放帧率吸附。
        frame=round(pos*self.info.fps)
        self.preview.scrub(frame/self.info.fps,commit=commit)

    def drag_mark(self,which,pos,commit):
        old=self.get_range() or (0,self.info.duration)
        pos=round(pos*self.info.fps)/self.info.fps
        position=clamp_range_mark(which,pos,*old,self.info.duration,self.info.step)
        self.app.set_mark(which,position)
        self.preview.seek(position,immediate=commit)
        self.refresh_timeline()

    def mark(self,which):
        self.preview.pause()
        current=self.preview.position
        previous=self.get_range()
        # 当新一段位于上一段之后/之前时，避免旧标记令新范围无效。
        if previous:
            if which=="in" and current>=previous[1]:
                self.app.set_mark("out",self.info.duration)
            elif which=="out" and current+self.info.step<=previous[0]:
                self.app.set_mark("in",0)
        self.app.set_mark(which,current,include_frame=which=="out")
        self.refresh_timeline()

    def add_clip(self):
        self.preview.pause()
        try:
            start,end=self.app.marked_range()
            validate_task(ClipTask("",start,end),self.info)
        except ValueError as exc:
            messagebox.showwarning("时间范围",str(exc),parent=self)
            return
        self.close("clip")

    def add_snapshot(self):
        self.preview.pause()
        if self.preview.loading or not self.preview.frame_valid:
            messagebox.showinfo("等待预览","请等待画面定位成功后再添加截图。",parent=self)
            return
        self.close("snapshot")

    def close(self,action=None):
        if self._closed:return
        self._closed=True
        self.final_position=self.preview.position
        self.action=action
        self.preview.shutdown()
        for var,ident in self._traces:
            try:var.trace_remove("write",ident)
            except tk.TclError:pass
        try:self.grab_release()
        except tk.TclError:pass
        self.destroy()


# ======================== 批量导出 ========================

class ExportCancelled(Exception):
    pass


class ExportRunner:
    def __init__(self,log):
        self.log=log
        self.cancelled=threading.Event()
        self.proc=None
        self.lock=threading.Lock()

    def cancel(self):
        self.cancelled.set()
        with self.lock:
            if self.proc and self.proc.poll() is None:
                try: self.proc.kill()
                except OSError: pass

    def check(self):
        if self.cancelled.is_set():
            raise ExportCancelled("已取消导出。已经完成的文件会保留。")

    def run(self,cmd):
        self.check()
        with subprocess.Popen(cmd,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,
                              text=True,encoding="utf-8",errors="replace",bufsize=1,
                              creationflags=CREATE_FLAGS) as proc:
            with self.lock:
                self.proc=proc
                if self.cancelled.is_set(): proc.kill()
            last=[]
            for line in proc.stdout:
                line=line.strip()
                if line:
                    last=(last+[line])[-8:]
                    self.log(line)
            code=proc.wait()
        with self.lock: self.proc=None
        self.check()
        if code:
            raise RuntimeError("FFmpeg 导出失败\n" + "\n".join(last))


def output_plan(info,tasks,output_dir,video_format,image_format,overwrite=False):
    if video_format not in ("gif","mp4") or image_format not in ("jpg","png"):
        raise ValueError("输出格式无效。")
    if not tasks:
        raise ValueError("请先添加一个片段或截图任务。")
    output_dir=Path(output_dir).expanduser().resolve()
    seen=set()
    result=[]
    for task in tasks:
        validate_task(task,info)
        ext=image_format if task.end is None else video_format
        target=output_dir/output_name(task,info,ext)
        if target.resolve()==info.path.resolve():
            raise ValueError("不能覆盖输入视频。")
        if target.name.casefold() in seen:
            raise ValueError(f"存在重复文件名：{target.name}")
        seen.add(target.name.casefold())
        if target.exists() and not overwrite:
            raise FileExistsError(f"已存在：{target}\n如需覆盖，请勾选“覆盖同名文件”。")
        result.append((task,target,ext))
    return result


def export_one(info,task,target,ext,runner,fps=None,width=None,crf=18,overwrite=False,keep_audio=False):
    runner.check()
    target.parent.mkdir(parents=True,exist_ok=True)
    crop_filter=None
    if task.crop is not None:
        x,y,w,h=normalize_crop(task.crop,(info.width,info.height))
        crop_filter=f"crop={w}:{h}:{x}:{y}:exact=1"
    base=[info.ffmpeg,"-hide_banner","-loglevel","warning","-stats","-nostdin","-y",
          "-ss",f"{task.start:.6f}"]
    if task.end is not None: base+=["-t",f"{task.end-task.start:.6f}"]
    base+=["-i",str(info.path)]

    # 最终文件先生成到同目录临时文件夹，成功后才替换正式输出。
    with tempfile.TemporaryDirectory(prefix=".clip_export_",dir=target.parent) as tmp:
        temp=Path(tmp)/target.name
        if task.effects:
            export_effects(info,task,temp,ext,runner,base,crop_filter,fps,width,crf,tmp,keep_audio=keep_audio)
        elif ext in ("jpg","png"):
            cmd=base+["-map","0:v:0","-frames:v","1","-an","-threads","1","-update","1"]
            if crop_filter: cmd+=["-vf",crop_filter]
            cmd+=["-c:v","mjpeg","-q:v","2"] if ext=="jpg" else ["-c:v","png"]
            runner.run(cmd+["-abort_on","empty_output",str(temp)])
        elif ext=="mp4":
            vf=(crop_filter+"," if crop_filter else "")+"pad=ceil(iw/2)*2:ceil(ih/2)*2"
            runner.run(base+["-map","0:v:0"]+audio_export_args(keep_audio)+["-vf",vf,
                             "-c:v","libx264","-preset","fast","-crf",str(crf),
                             "-pix_fmt","yuv420p",
                             "-movflags","+faststart","-abort_on","empty_output",str(temp)])
        else:
            # GIF 两遍解码节省内存；不显式设置 FPS/宽度时保留原画面和帧时间戳。
            transforms=[]
            if crop_filter: transforms.append(crop_filter)
            if fps is not None: transforms.append(f"fps={fps}")
            if width is not None: transforms.append(f"scale='min({width},iw)':-1:flags=lanczos")
            prefix=",".join(transforms)
            palette=Path(tmp)/"palette.png"
            runner.log("GIF 1/2：生成调色板")
            runner.run(base+["-map","0:v:0","-an","-filter_threads","1",
                             "-vf",(prefix+"," if prefix else "")+"palettegen",
                             "-frames:v","1","-c:v","png","-threads","1","-update","1",
                             "-abort_on","empty_output",str(palette)])
            filters=(f"[0:v]{prefix}[v];[v][1:v]paletteuse=dither=sierra2_4a[out]"
                     if prefix else "[0:v][1:v]paletteuse=dither=sierra2_4a[out]")
            runner.log("GIF 2/2：应用调色板")
            runner.run(base+["-i",str(palette),"-filter_complex_threads","1",
                             "-filter_complex",filters,"-map","[out]","-an",
                             "-fps_mode","passthrough","-loop","0",
                             "-abort_on","empty_output",str(temp)])
        runner.check()
        if not temp.is_file() or not temp.stat().st_size:
            raise RuntimeError("FFmpeg 未生成有效文件。")
        if target.exists() and not overwrite:
            raise FileExistsError(target)
        os.replace(temp,target)
    return target


def export_batch(info,plan,runner,fps=None,width=None,crf=18,overwrite=False,on_progress=None,keep_audio=False):
    outputs=[]
    for i,(task,target,ext) in enumerate(plan,1):
        runner.check()
        runner.log(f"[{i}/{len(plan)}] {target.name}")
        export_one(info,task,target,ext,runner,fps,width,crf,overwrite,keep_audio=keep_audio)
        outputs.append(target)
        if on_progress: on_progress(i,len(plan),target)
    return outputs


# ======================== 多段剪辑合并 ========================

@dataclass
class MergeRequest:
    tasks: list[ClipTask]
    target: Path
    ext: str = "mp4"
    fps: int | None = None
    width: int | None = None
    crf: int = 18
    keep_audio: bool = False
    overwrite: bool = False


def merge_canvas(info,tasks,ext="mp4",allow_single=False):
    """保留各片段像素尺寸，把它们居中放进能容纳所有画面的最小公共画布。"""
    if len(tasks)<(1 if allow_single else 2):
        raise ValueError("没有可保留的视频区间。" if allow_single else "至少选择两个视频片段才能合并。")
    sizes=[]
    for task in tasks:
        validate_task(task,info)
        if task.end is None:
            raise ValueError("合并只接受视频时间范围，不接受单帧截图。")
        if task.crop is None:
            sizes.append((info.width,info.height))
        else:
            _,_,w,h=normalize_crop(task.crop,(info.width,info.height))
            sizes.append((w,h))
    w=max(x[0] for x in sizes)
    h=max(x[1] for x in sizes)
    if ext=="mp4":
        w=(w+1)//2*2
        h=(h+1)//2*2
    return w,h


def validate_merge(info,request):
    if request.ext not in ("mp4","gif"):
        raise ValueError("合并输出格式只能为 MP4 或 GIF。")
    if request.fps is not None and not 1<=request.fps<=100:
        raise ValueError("GIF 帧率须为 1～100 或留空。")
    if request.width is not None and request.width<=0:
        raise ValueError("GIF 最大宽度须为正整数或留空。")
    if not 0<=request.crf<=51:
        raise ValueError("MP4 CRF 须为 0～51。")
    target=request.target.resolve()
    if target.suffix.lower()!="."+request.ext:
        raise ValueError("输出扩展名与选择的格式不一致。")
    if target==info.path.resolve():
        raise ValueError("合并结果不能覆盖输入视频。")
    if target.exists() and not request.overwrite:
        raise FileExistsError(f"已存在：{target}\n可修改文件名或勾选覆盖同名输出。")
    if target.is_dir():
        raise ValueError(f"输出文件名指向目录：{target}")
    return merge_canvas(info,request.tasks,request.ext)


def render_merge_part(info,task,canvas,target,runner,keep_audio,tmp):
    """逐段按原时间和原像素渲染到无损中间文件，避免同时打开大量源视频解码器。"""
    duration=task.end-task.start
    base=[info.ffmpeg,"-hide_banner","-loglevel","warning","-stats","-nostdin","-y",
          "-ss",f"{task.start:.9f}","-t",f"{duration:.9f}","-i",str(info.path)]
    w,h=canvas
    transforms=[]
    if task.crop is not None:
        x,y,cw,ch=normalize_crop(task.crop,(info.width,info.height))
        transforms.append(f"crop={cw}:{ch}:{x}:{y}:exact=1")
    transforms += ["format=yuv444p",f"pad={w}:{h}:(ow-iw)/2:(oh-ih)/2:color=black","setsar=1"]
    filters=",".join(transforms)
    if task.effects:
        # 使用与单段导出完全相同的时间控制、马赛克和文字图层。
        inputs,graph,label=effect_filter_graph(info,task,tmp)
        graph.append(f"[{label}]{filters}[mergevideo]")
        cmd=base+inputs+["-filter_complex_threads","1","-filter_complex",";".join(graph),
                         "-map","[mergevideo]"]
    else:
        cmd=base+["-map","0:v:0","-vf",filters]
    if keep_audio and info.audio_streams:
        # PCM 避免每段 AAC 重复编码引起的静音间隔和累计延迟。
        # 补齐短音轨；所有片段使用统一采样率，不改变声道数。
        cmd+=["-map","0:a?","-af","aresample=48000:async=1:first_pts=0,apad",
              "-c:a","pcm_s16le","-ar","48000"]
    else:
        cmd+=["-an"]
    runner.run(cmd+["-c:v","ffv1","-level","3","-threads","2","-pix_fmt","yuv444p",
                    "-fps_mode","passthrough","-t",f"{duration:.9f}","-abort_on","empty_output",str(target)])
    if not target.is_file() or not target.stat().st_size:
        raise RuntimeError(f"没有成功生成中间片段：{task.name}")


def export_merged(info,request,runner,on_progress=None):
    """顺序合并多段，最终只编码一次；成功才提交正式输出，失败/取消自动清理中间文件。"""
    canvas=validate_merge(info,request)
    target=request.target.resolve()
    target.parent.mkdir(parents=True,exist_ok=True)
    keep_audio=request.ext=="mp4" and request.keep_audio and bool(info.audio_streams)
    total=len(request.tasks)+1
    with tempfile.TemporaryDirectory(prefix=".clip_merge_",dir=target.parent) as tmp:
        work=Path(tmp)
        parts=[]
        for i,task in enumerate(request.tasks,1):
            runner.check()
            runner.log(f"合并 {i}/{len(request.tasks)}：渲染 {task.name}")
            part=work/f"part_{i:05d}.mkv"
            part_work=work/f"assets_{i:05d}"
            part_work.mkdir()
            render_merge_part(info,task,canvas,part,runner,keep_audio,part_work)
            parts.append(part)
            if on_progress:on_progress(i,total,f"已准备：{task.name}")
        runner.check()
        # 只使用程序创建的 ASCII 相对文件名；兼容中文输出路径及路径空格。
        concat_file=work/"concat.txt"
        concat_file.write_text("ffconcat version 1.0\n"+"".join(f"file '{p.name}'\n" for p in parts),encoding="ascii")
        temp=work/("merged."+request.ext)
        base=[info.ffmpeg,"-hide_banner","-loglevel","warning","-stats","-nostdin","-y",
              "-f","concat","-safe","1","-i",str(concat_file)]
        runner.log("正在合并所有片段并生成最终文件")
        if request.ext=="mp4":
            runner.run(base+["-map","0:v:0"]+audio_export_args(keep_audio)+
                       ["-c:v","libx264","-preset","fast","-crf",str(request.crf),"-pix_fmt","yuv420p",
                        "-fps_mode","vfr","-movflags","+faststart","-abort_on","empty_output",str(temp)])
        else:
            transforms=[]
            if request.fps is not None:transforms.append(f"fps={request.fps}")
            if request.width is not None:transforms.append(f"scale='min({request.width},iw)':-1:flags=lanczos")
            prefix=",".join(transforms)
            palette=work/"palette.png"
            runner.log("GIF 1/2：为整个合并视频生成统一调色板")
            runner.run(base+["-map","0:v:0","-an","-filter_threads","1","-vf",
                             (prefix+"," if prefix else "")+"palettegen",
                             "-frames:v","1","-c:v","png","-threads","1","-update","1",
                             "-abort_on","empty_output",str(palette)])
            graph=(f"[0:v]{prefix}[v];[v][1:v]paletteuse=dither=sierra2_4a[out]" if prefix
                   else "[0:v][1:v]paletteuse=dither=sierra2_4a[out]")
            runner.log("GIF 2/2：生成合并动图")
            runner.run(base+["-i",str(palette),"-filter_complex_threads","1","-filter_complex",graph,
                             "-map","[out]","-an","-fps_mode","passthrough","-loop","0",
                             "-abort_on","empty_output",str(temp)])
        runner.check()
        if not temp.is_file() or not temp.stat().st_size:
            raise RuntimeError("未生成有效的合并文件。")
        if target.exists() and not request.overwrite:
            raise FileExistsError(target)
        if target.resolve()==info.path.resolve():
            raise ValueError("不能覆盖输入视频。")
        os.replace(temp,target)
        if on_progress:on_progress(total,total,"合并完成")
    return target


def prepare_merged_edit(info,tasks,work,runner,on_progress=None,allow_single=False):
    """先生成可播放、可二次编辑的无损合并草稿，不产生正式导出文件。"""
    work=Path(work)
    work.mkdir(parents=True,exist_ok=True)
    # 保留所有源音轨供预览，与最终导出是否保留声音无关。
    canvas=merge_canvas(info,tasks,"gif",allow_single=allow_single)
    total=len(tasks)+1
    parts=[]
    for i,task in enumerate(tasks,1):
        runner.check()
        runner.log(f"准备合并草稿 {i}/{len(tasks)}：{task.name}")
        part=work/f"part_{i:05d}.mkv"
        assets=work/f"assets_{i:05d}"
        assets.mkdir()
        render_merge_part(info,task,canvas,part,runner,bool(info.audio_streams),assets)
        parts.append(part)
        if on_progress:on_progress(i,total,f"已准备：{task.name}")
    runner.check()
    concat_file=work/"concat.txt"
    concat_file.write_text("ffconcat version 1.0\n"+"".join(f"file '{p.name}'\n" for p in parts),encoding="ascii")
    draft=work/"merged_edit.mkv"
    # 无损中间片段已经统一画布、像素格式、音频参数；这里只做流复制。
    runner.run([info.ffmpeg,"-hide_banner","-loglevel","warning","-stats","-nostdin","-y",
                "-f","concat","-safe","1","-i",str(concat_file),"-map","0:v:0","-map","0:a?",
                "-c","copy","-abort_on","empty_output",str(draft)])
    runner.check()
    if not draft.is_file() or not draft.stat().st_size:
        raise RuntimeError("未能生成合并预览草稿。")
    draft_info=probe_video(draft,info.ffmpeg)
    runner.check()
    # 草稿已合成，及时释放各段大文件和临时文字图层。
    for part in parts:part.unlink()
    concat_file.unlink()
    for directory in work.glob("assets_*"):shutil.rmtree(directory,ignore_errors=True)
    if on_progress:on_progress(total,total,"合并草稿已准备，可编辑")
    return draft_info


@dataclass
class MergedOutput:
    target: Path
    ext: str
    fps: int | None = None
    width: int | None = None
    crf: int = 18
    keep_audio: bool = False
    overwrite: bool = False


def validate_merged_output(original_info,draft_info,task,settings):
    validate_task(task,draft_info)
    if task.end is None:raise ValueError("合并草稿必须是视频片段。")
    if settings.ext not in ("mp4","gif") or settings.target.suffix.lower()!="."+settings.ext:
        raise ValueError("无效的合并输出格式。")
    if settings.fps is not None and not 1<=settings.fps<=100:
        raise ValueError("GIF 帧率须为 1～100 或留空。")
    if settings.width is not None and settings.width<=0:
        raise ValueError("GIF 最大宽度须为正整数或留空。")
    if not 0<=settings.crf<=51:raise ValueError("MP4 CRF 须为 0～51。")
    target=settings.target.resolve()
    if target in (original_info.path.resolve(),draft_info.path.resolve()):
        raise ValueError("不能覆盖原视频或合并编辑草稿。")
    if target.is_dir():raise ValueError("输出文件名指向目录。")
    if target.exists() and not settings.overwrite:
        raise FileExistsError(f"已存在：{target}\n请修改文件名或勾选覆盖同名输出。")


def export_edited_merge(original_info,draft_info,task,settings,runner):
    """导出二次编辑后的合并成片，只进行一次最终有损编码。"""
    validate_merged_output(original_info,draft_info,task,settings)
    return export_one(draft_info,task,settings.target.resolve(),settings.ext,runner,
                      fps=settings.fps,width=settings.width,crf=settings.crf,
                      overwrite=settings.overwrite,keep_audio=settings.ext=="mp4" and settings.keep_audio)


# ======================== 单文件 / 文件夹格式转换 ========================

VIDEO_INPUT_EXTS=frozenset((
    ".mp4",".mov",".m4v",".mkv",".avi",".webm",".wmv",".flv",".f4v",
    ".ts",".mts",".m2ts",".mpg",".mpeg",".vob",".3gp",".3g2",".rm",
    ".rmvb",".asf",".ogv",".divx",".mxf",".gif"
))
IMAGE_INPUT_EXTS=frozenset((
    ".jpg",".jpeg",".jpe",".jfif",".png",".apng",".bmp",".dib",".webp",
    ".tif",".tiff",".ico",".icns",".gif",".heic",".heif",".avif",
    ".tga",".ppm",".pgm",".pbm",".pnm",".psd",".qoi",".jp2",".j2k"
))
VIDEO_OUTPUTS=("mp4","gif","mov","mkv","webm","avi")
IMAGE_OUTPUTS=("jpg","png","webp","bmp","tiff")
CONVERT_MODES={"自动混合":"auto","仅视频 / GIF":"video","仅图片":"image"}


@dataclass(frozen=True)
class ConversionJob:
    source: Path
    target: Path
    kind: str
    fmt: str


@dataclass(frozen=True)
class ConversionOptions:
    fps: int | None = None
    gif_width: int | None = None
    crf: int = 18
    image_quality: int = 95
    overwrite: bool = False
    reencode_same: bool = False
    overwrite_source: bool = False
    keep_audio: bool = False


def clean_path(value):
    """兼容手动粘贴 Windows 带引号的绝对路径。"""
    value=str(value).strip().strip('"')
    if not value:
        raise ValueError("请输入文件或文件夹路径。")
    return Path(os.path.expandvars(value)).expanduser().resolve()


def default_conversion_output(source):
    source=clean_path(source)
    return source/"output" if source.is_dir() else source.parent


def media_kind(path,mode="auto"):
    ext=path.suffix.casefold()
    # GIF 在自动模式按动图处理；仅图片模式允许取 GIF 第一帧。
    if mode=="image":
        return "image" if ext in IMAGE_INPUT_EXTS else None
    if mode=="video":
        return "video" if ext in VIDEO_INPUT_EXTS else None
    if ext in VIDEO_INPUT_EXTS: return "video"
    if ext in IMAGE_INPUT_EXTS: return "image"
    return None


def _within(path,parent):
    return path==parent or parent in path.parents


def _path_key(path):
    # 所有平台均以不区分大小写的形式检查重名，保证 Windows 批量输出安全。
    return str(path.resolve()).casefold()


def _conversion_files(source,output,recursive,check):
    if source.is_file():
        return [source]
    if not source.is_dir():
        raise FileNotFoundError(f"输入路径不存在：{source}")
    files=[]
    # 即使开启递归，已生成的输出目录也不会被再次当成输入。
    excluded=output if output!=source and _within(output,source) else None
    if not recursive:
        for p in source.iterdir():
            check()
            if p.is_file():
                files.append(p)
    else:
        for directory,dirs,names in os.walk(source,followlinks=False):
            check()
            here=Path(directory)
            dirs[:]=[name for name in sorted(dirs)
                     if not (excluded and _within((here/name).resolve(),excluded))
                     and not (here/name).is_symlink()]
            for name in names:
                check()
                p=here/name
                if p.is_file():
                    files.append(p)
    return sorted(files,key=lambda p:str(p).casefold())


def plan_conversion(input_path,output_path="",mode="auto",video_format="mp4",
                    image_format="jpg",recursive=False,overwrite=False,
                    overwrite_source=False,check=lambda:None):
    """生成确定性批量任务；默认不覆盖输入，只有显式原地模式允许替换自身。"""
    if mode not in ("auto","video","image"):
        raise ValueError("不支持的转换模式。")
    if video_format not in VIDEO_OUTPUTS or image_format not in IMAGE_OUTPUTS:
        raise ValueError("不支持的目标格式。")
    source=clean_path(input_path)
    if not source.exists():
        raise FileNotFoundError(f"输入路径不存在：{source}")
    output=(source if source.is_dir() else source.parent) if overwrite_source else (
        clean_path(output_path) if str(output_path).strip().strip('"') else default_conversion_output(source))
    if output.exists() and not output.is_dir():
        raise ValueError(f"输出路径不是文件夹：{output}")
    files=_conversion_files(source,output,recursive,check)
    # 保护文件夹中的所有文件，不仅是这次所选类型的输入。
    protected={_path_key(p) for p in files}
    reserved=set()
    jobs=[]
    ignored=0
    for p in files:
        check()
        kind=media_kind(p,mode)
        if kind is None or (overwrite_source and p.is_symlink()):
            ignored+=1
            continue
        fmt=video_format if kind=="video" else image_format
        parent=p.parent if overwrite_source else output
        if not overwrite_source and source.is_dir() and recursive:
            parent=output/p.relative_to(source).parent
        # 完整文件名无冲突时沿用源文件名；冲突才加 output_，再冲突自动编号。
        name=p.stem
        target=(p if overwrite_source and p.suffix.lower()=="."+fmt else parent/f"{name}.{fmt}")
        n=1
        while True:
            check()
            key=_path_key(target)
            own_source=overwrite_source and target.resolve()==p.resolve()
            if (key not in reserved and (key not in protected or own_source)
                    and not target.is_dir()
                    and ((overwrite and not overwrite_source) or own_source or not target.exists())):
                break
            target=parent/(f"output_{name}.{fmt}" if n==1 else f"output_{name}_{n}.{fmt}")
            n+=1
        reserved.add(_path_key(target))
        jobs.append(ConversionJob(p,target,kind,fmt))
    if not jobs:
        raise ValueError("没有找到符合转换模式的媒体文件。GIF 在“自动混合”中属于视频；若需静态图片，选择“仅图片”。")
    return output,jobs,ignored


def check_conversion_options(options):
    if options.fps is not None and not 1<=options.fps<=100:
        raise ValueError("GIF 帧率须为 1～100 或留空。")
    if options.gif_width is not None and options.gif_width<=0:
        raise ValueError("GIF 最大宽度须为正整数或留空。")
    if not 0<=options.crf<=51:
        raise ValueError("视频 CRF 须为 0～51。")
    if not 1<=options.image_quality<=100:
        raise ValueError("JPG/WebP 质量须为 1～100。")


def _same_media_format(job):
    suffix=job.source.suffix.lower().lstrip(".")
    suffix={"jpeg":"jpg","jpe":"jpg","jfif":"jpg","tif":"tiff","dib":"bmp"}.get(suffix,suffix)
    return suffix==job.fmt


def _copy_media(source,target,runner):
    # 分块拷贝，避免复制大型 MP4 时无法取消。
    with source.open("rb") as src,target.open("wb") as dst:
        while True:
            runner.check()
            data=src.read(1024*1024)
            if not data:break
            dst.write(data)
    try: shutil.copystat(source,target)
    except OSError: pass


def _opaque_rgb(image):
    # JPG/BMP 不支持透明背景，按白色背景合成而不是将透明像素变黑。
    if "A" in image.getbands() or "transparency" in image.info:
        rgba=image.convert("RGBA")
        background=Image.new("RGBA",rgba.size,"white")
        background.alpha_composite(rgba)
        return background.convert("RGB")
    return image.convert("RGB")


def convert_image(source,target,fmt,options,runner):
    if Image is None:
        raise RuntimeError("图片格式转换需要 Pillow，请在当前 Python 环境运行：pip install -U pillow")
    if source.suffix.lower() in (".heic",".heif"):
        # 可选插件；如果 Pillow 已支持则不强制额外安装。
        try:
            import pillow_heif
            pillow_heif.register_heif_opener()
        except ImportError: pass
    runner.check()
    try:
        original=Image.open(source)
    except Exception as exc:
        if source.suffix.lower() in (".heic",".heif"):
            raise RuntimeError("无法读取 HEIC/HEIF，可尝试安装 pillow-heif：pip install pillow-heif") from exc
        raise
    with original:
        # 图片模式对多帧图片使用第一帧，不隐式导出所有帧。
        original.seek(0)
        original.load()
        image=ImageOps.exif_transpose(original)
        quality=options.image_quality
        if fmt=="jpg":
            _opaque_rgb(image).save(target,format="JPEG",quality=quality,subsampling=0,optimize=True)
        elif fmt=="png":
            if image.mode=="P" and "transparency" in image.info:
                image=image.convert("RGBA")
            elif image.mode=="I;16B":
                image=image.convert("I;16")
            elif image.mode not in ("1","L","LA","RGB","RGBA","P","I","I;16"):
                image=image.convert("RGBA" if "A" in image.getbands() else "RGB")
            image.save(target,format="PNG",compress_level=6)
        elif fmt=="webp":
            image=image.convert("RGBA" if "A" in image.getbands() or "transparency" in image.info else "RGB")
            image.save(target,format="WEBP",quality=quality,method=4)
        elif fmt=="bmp":
            _opaque_rgb(image).save(target,format="BMP")
        elif fmt=="tiff":
            if image.mode=="P" and "transparency" in image.info:image=image.convert("RGBA")
            image.save(target,format="TIFF",compression="tiff_deflate")
        else:
            raise ValueError(f"不支持的图片格式：{fmt}")
    runner.check()


def convert_video(source,target,fmt,ffmpeg,options,runner,tmp):
    """整段视频转换：不加剪辑起止时间，GIF 高质量两遍调色板。"""
    if not ffmpeg:
        raise RuntimeError("请先配置 FFmpeg。")
    base=[ffmpeg,"-hide_banner","-loglevel","warning","-stats","-nostdin","-y"]
    # 动图只解码其实际帧序列一次，避免输入无限循环。
    if source.suffix.lower()==".gif":base+=["-ignore_loop","1"]
    base+=["-i",str(source)]
    if fmt=="gif":
        transforms=[]
        if options.fps is not None:transforms.append(f"fps={options.fps}")
        if options.gif_width is not None:transforms.append(f"scale='min({options.gif_width},iw)':-1:flags=lanczos")
        prefix=",".join(transforms)
        palette=Path(tmp)/"palette.png"
        runner.log("GIF 1/2：生成调色板")
        runner.run(base+["-map","0:v:0","-an","-filter_threads","1","-vf",
                         (prefix+"," if prefix else "")+"palettegen",
                         "-frames:v","1","-c:v","png","-threads","1","-update","1",
                         "-abort_on","empty_output",str(palette)])
        graph=(f"[0:v]{prefix}[v];[v][1:v]paletteuse=dither=sierra2_4a[out]"
               if prefix else "[0:v][1:v]paletteuse=dither=sierra2_4a[out]")
        runner.log("GIF 2/2：生成动图")
        runner.run(base+["-i",str(palette),"-filter_complex_threads","1","-filter_complex",graph,
                         "-map","[out]","-an","-fps_mode","passthrough","-loop","0",
                         "-abort_on","empty_output",str(target)])
        return
    # yuv420p 对 PPT、播放器等兼容性较好；奇数尺寸补最多 1 像素，不缩小画面。
    cmd=base+["-map","0:v:0","-sn","-dn","-vf","pad=ceil(iw/2)*2:ceil(ih/2)*2",
              "-pix_fmt","yuv420p"]
    if fmt in ("mp4","mov","mkv"):
        cmd+=audio_export_args(options.keep_audio)+["-c:v","libx264","-preset","fast","-crf",str(options.crf),
              "-fps_mode","vfr"]
        if fmt in ("mp4","mov"):cmd+=["-movflags","+faststart"]
    elif fmt=="webm":
        cmd+=audio_export_args(options.keep_audio,"libopus","128k")+["-c:v","libvpx-vp9","-crf",str(options.crf),"-b:v","0",
              "-deadline","good","-cpu-used","4","-fps_mode","vfr"]
    elif fmt=="avi":
        cmd+=audio_export_args(options.keep_audio,"libmp3lame")+["-c:v","mpeg4","-q:v","2"]
    else:
        raise ValueError(f"不支持的视频格式：{fmt}")
    runner.run(cmd+["-abort_on","empty_output",str(target)])


def _needs_ffmpeg(job,options):
    # 同格式复制不能绕过静音选项；GIF 本身没有音轨。
    return job.kind=="video" and (not _same_media_format(job) or options.reencode_same
            or (job.fmt=="gif" and (options.fps is not None or options.gif_width is not None))
            or (job.fmt!="gif" and not options.keep_audio))


def copy_video_without_audio(source,target,fmt,ffmpeg,runner):
    """同格式静音直接重封装，保留原视频编码、不损失画质。"""
    if not ffmpeg:raise RuntimeError("请先配置 FFmpeg。")
    cmd=[ffmpeg,"-hide_banner","-loglevel","warning","-stats","-nostdin","-y",
         "-i",str(source),"-map","0","-map","-0:a?","-c","copy","-an"]
    if fmt in ("mp4","mov"):cmd+=["-movflags","+faststart"]
    runner.run(cmd+["-abort_on","empty_output",str(target)])


def convert_one(job,options,runner,ffmpeg=None):
    runner.check()
    check_conversion_options(options)
    same_path=job.source.resolve()==job.target.resolve()
    if same_path and not options.overwrite_source:
        raise ValueError("不允许原地覆盖输入文件。")
    job.target.parent.mkdir(parents=True,exist_ok=True)
    if job.target.exists() and not ((options.overwrite and not options.overwrite_source) or (same_path and options.overwrite_source)):
        raise FileExistsError(job.target)
    # 写到同目录临时文件，只有成功后才提交，取消/失败不会留下损坏的正式文件。
    with tempfile.TemporaryDirectory(prefix=".media_convert_",dir=job.target.parent) as tmp:
        target=Path(tmp)/job.target.name
        same=_same_media_format(job) and not options.reencode_same
        if job.fmt=="gif" and (options.fps is not None or options.gif_width is not None):
            same=False
        strip_audio=same and job.kind=="video" and job.fmt!="gif" and not options.keep_audio
        if same and same_path and not strip_audio:
            return "已是目标格式，保留原文件"
        if strip_audio:
            copy_video_without_audio(job.source,target,job.fmt,ffmpeg,runner)
            result="已静音（视频无损复制）"
        elif same:
            _copy_media(job.source,target,runner)
            result="已复制（同格式）"
        elif job.kind=="image":
            convert_image(job.source,target,job.fmt,options,runner)
            result="已转换"
        else:
            convert_video(job.source,target,job.fmt,ffmpeg,options,runner,tmp)
            result="已转换"
        runner.check()
        if not target.is_file() or not target.stat().st_size:
            raise RuntimeError("没有生成有效输出文件。")
        if job.target.exists() and not ((options.overwrite and not options.overwrite_source) or (same_path and options.overwrite_source)):
            raise FileExistsError(job.target)
        if job.source.resolve()==job.target.resolve() and not options.overwrite_source:
            raise ValueError("不允许覆盖输入文件。")
        os.replace(target,job.target)
        if options.overwrite_source:
            if same_path:
                result="已原地替换"
            else:
                # 目标已经成功写入才删除旧格式；删除失败时保留原文件并报告。
                try:
                    job.source.unlink()
                    result="已转换并删除原文件"
                except OSError as exc:
                    result="已转换，原文件未删除"
                    runner.log(f"无法删除源文件 {job.source}：{exc}")
    return result


def convert_batch(jobs,options,runner,ffmpeg_path="ffmpeg",on_status=None):
    check_conversion_options(options)
    # 仅有图片任务时，不依赖 FFmpeg 或 FFprobe。
    needs_video=any(_needs_ffmpeg(job,options) for job in jobs)
    ffmpeg=None
    ffmpeg_error=None
    if needs_video:
        try:
            ffmpeg,_=resolve_tools(ffmpeg_path)
        except (ValueError,OSError) as exc:
            # 混合批次即使无法处理视频，也继续处理图片。
            ffmpeg_error=str(exc)
    ok=[]
    failed=[]
    for i,job in enumerate(jobs,1):
        runner.check()
        runner.log(f"[{i}/{len(jobs)}] {job.source.name} -> {job.target.name}")
        if on_status:on_status(i,job,"转换中",None)
        try:
            if ffmpeg_error and _needs_ffmpeg(job,options):
                raise RuntimeError(ffmpeg_error)
            status=convert_one(job,options,runner,ffmpeg)
            ok.append(job.target)
            if on_status:on_status(i,job,status,None)
        except ExportCancelled:
            if on_status:on_status(i,job,"已取消",None)
            raise
        except Exception as exc:
            failed.append((job.source,str(exc)))
            runner.log(f"失败：{job.source.name}：{exc}")
            if on_status:on_status(i,job,"失败",str(exc))
    return ok,failed


# ======================== 第二步：裁剪编辑窗口 ========================

class CropEditor(tk.Toplevel):
    """裁剪、马赛克、文字共用一份原视频预览；每个效果独立设置时间。"""
    def __init__(self,parent,info,task,new_task=True,audio_var=None,merge_mode=False,restore_memory=None,operation="合并"):
        super().__init__(parent)
        self.withdraw()
        self.transient(parent)
        self.title(f"{operation}视频编辑 · 裁剪、打码与文字" if merge_mode else "第二步 · 裁剪、打码与文字")
        self.configure(bg=BG)
        self.resizable(False,False)
        self.info,self.task=info,task
        self.operation=operation
        self.result=None
        self.region=task.crop
        self.crop_source_size=(info.width,info.height)
        self.crop_store=CropPresetStore()
        if restore_memory is None:
            restore_memory=new_task
        self.effects=[replace(e) for e in task.effects]
        self.selected=None
        self.anchor=self.drag_rect=self.mode=None
        self._sync=False
        self._time_marks={}
        body=ttk.Frame(self,padding=12)
        body.pack(fill="both",expand=True)
        ttk.Label(body,text=f"{operation}视频 · 整体画面编辑" if merge_mode else "画面编辑",style="Heading.TLabel").pack(anchor="w")
        ttk.Label(body,text=(f"预览的是完整{operation}草稿，裁剪框作用于整个成片，效果时间从{operation}后 00:00 开始。"
                             if merge_mode else "选择裁剪、马赛克或文字后，拖动框内移动，拖动边角调整大小。"),
                  foreground="#64748b",wraplength=800).pack(anchor="w",pady=(3,7))

        sw,sh=self.winfo_screenwidth(),self.winfo_screenheight()
        workspace=ttk.Frame(body)
        workspace.pack(fill="both",expand=True)
        left=ttk.Frame(workspace)
        left.pack(side="left",fill="both",expand=True)
        panel=ttk.Frame(workspace,padding=(12,0,0,0))
        panel.pack(side="right",fill="y")

        self.preview=VideoPreview(left,max_size=(max(300,min(1020,sw-460)),
                                                 max(145,min(475,sh-405))),audio_var=audio_var)
        self.preview.pack(fill="x")
        self.preview.frame_transform=lambda png:preview_effects(
            png,self.effects,self.preview.position,(info.width,info.height))
        self.preview.load(info,task.start,task.end if task.end is not None else task.start,task.start)
        self.pw,self.ph=self.preview.size
        self.canvas=self.preview.canvas
        self.shades=[self.canvas.create_rectangle(0,0,0,0,fill="#000000",stipple="gray50",outline="",tags=("crop_overlay",))
                     for _ in range(4)]
        self.box=self.canvas.create_rectangle(0,0,0,0,outline="#4be0a6",width=2,tags=("crop_overlay",))
        self.control_points={key:self.canvas.create_rectangle(0,0,0,0,fill="#4be0a6",outline="#157454",tags=("crop_overlay",))
                             for key in handles((0,0,1,1))}
        self.coords=tk.StringVar()
        ttk.Label(left,textvariable=self.coords,foreground=GREEN).pack(anchor="w",pady=(6,3))

        crop_panel=ttk.Labelframe(left,text="裁剪记忆 / 预设",padding=5)
        crop_panel.pack(fill="x",pady=(2,0))
        preset_tools=ttk.Frame(crop_panel)
        preset_tools.pack(fill="x")
        self.last_crop_btn=ttk.Button(preset_tools,text="上次裁剪",command=self.restore_last_crop)
        self.last_crop_btn.pack(side="left")
        ttk.Button(preset_tools,text="保存当前为预设…",command=self.save_crop_preset).pack(side="left",padx=5)
        self.manage_crop_btn=ttk.Button(preset_tools,text="删除预设…",command=self.delete_crop_preset)
        self.manage_crop_btn.pack(side="left")
        self.preset_grid=ttk.Frame(crop_panel)
        self.preset_grid.pack(fill="x",pady=(3,0))
        self.refresh_crop_presets()

        buttons=ttk.Frame(panel)
        buttons.pack(fill="x",pady=(0,5))
        ttk.Button(buttons,text="裁剪",command=self.select_crop).pack(side="left",fill="x",expand=True)
        ttk.Button(buttons,text="+ 打码",command=lambda:self.add_effect("mosaic")).pack(side="left",padx=3,fill="x",expand=True)
        ttk.Button(buttons,text="+ 文字",command=lambda:self.add_effect("text")).pack(side="left",fill="x",expand=True)
        self.effects_tree=ttk.Treeview(panel,columns=("kind","span"),show="headings",height=3,selectmode="browse")
        self.effects_tree.heading("kind",text="效果")
        self.effects_tree.heading("span",text="生效区间（成片）" if merge_mode else "生效区间（原视频）")
        self.effects_tree.column("kind",width=88,minwidth=70,stretch=False)
        self.effects_tree.column("span",width=218,minwidth=160)
        self.effects_tree.pack(fill="x")
        self.effects_tree.bind("<<TreeviewSelect>>",self.select_effect)
        toolbar=ttk.Frame(panel)
        toolbar.pack(fill="x",pady=(3,6))
        ttk.Button(toolbar,text="删除效果",command=self.remove_effect).pack(side="right")
        ttk.Button(toolbar,text="上移",command=lambda:self.move_effect(-1)).pack(side="left")
        ttk.Button(toolbar,text="下移",command=lambda:self.move_effect(1)).pack(side="left",padx=3)

        self.settings=ttk.Labelframe(panel,text="效果属性",padding=6)
        self.settings.pack(fill="x")
        self.start_var=tk.StringVar()
        self.end_var=tk.StringVar()
        self.block_var=tk.StringVar(value="20")
        self.font_var=tk.StringVar(value="48")
        self.color_var=tk.StringVar(value="#ffffff")
        self.start_row=ttk.Frame(self.settings)
        self.end_row=ttk.Frame(self.settings)
        for row,label,var,which in ((self.start_row,"起点",self.start_var,"start"),(self.end_row,"终点",self.end_var,"end")):
            ttk.Label(row,text=label,width=4).pack(side="left")
            ttk.Entry(row,textvariable=var,width=15).pack(side="left",padx=3)
            ttk.Button(row,text="当前帧",command=lambda w=which:self.mark_effect(w)).pack(side="left")
        self.time_tip=ttk.Label(self.settings,text="时间为编辑后成片时间，标记终点含当前帧。" if merge_mode else "时间为原视频时间，标记终点含当前帧。",foreground="#64748b",wraplength=285)
        self.active_var=tk.StringVar(value="")
        self.active_label=ttk.Label(self.settings,textvariable=self.active_var,foreground=GREEN)
        self.preview.on_position=lambda pos:self.update_active_status()
        self.mosaic_row=ttk.Frame(self.settings)
        ttk.Label(self.mosaic_row,text="颗粒大小（像素）").pack(side="left")
        ttk.Spinbox(self.mosaic_row,from_=2,to=500,increment=2,textvariable=self.block_var,width=6).pack(side="left",padx=5)
        self.text_row=ttk.Frame(self.settings)
        ttk.Label(self.text_row,text="文字（可输入多行）").pack(anchor="w")
        self.text_input=tk.Text(self.text_row,height=3,width=24,wrap="word",font=FONT)
        self.text_input.pack(fill="x",pady=(2,4))
        text_style=ttk.Frame(self.text_row)
        text_style.pack(fill="x")
        ttk.Label(text_style,text="字号").pack(side="left")
        ttk.Spinbox(text_style,from_=8,to=500,increment=2,textvariable=self.font_var,width=5).pack(side="left",padx=4)
        ttk.Button(text_style,text="颜色…",command=self.choose_color).pack(side="left",padx=3)
        self.color_chip=tk.Label(text_style,bg="#ffffff",width=2,relief="solid",bd=1)
        self.color_chip.pack(side="left",padx=3)
        self.apply_btn=ttk.Button(self.settings,text="应用属性 / 更新预览",style="Accent.TButton",command=self.apply_settings)
        self.empty_tip=ttk.Label(self.settings,text="选择一个效果后编辑其时间和属性。",foreground="#64748b",wraplength=260)
        if Image is None:
            ttk.Label(panel,text="打码和文字功能需安装 Pillow：\npip install pillow",foreground="#a15816",wraplength=300).pack(anchor="w",pady=5)

        name_row=ttk.Frame(body)
        name_row.pack(fill="x",pady=(7,5))
        ttk.Label(name_row,text="文件名").pack(side="left",padx=(0,8))
        self.name_var=tk.StringVar(value=task.name)
        ttk.Entry(name_row,textvariable=self.name_var).pack(side="left",fill="x",expand=True)
        ttk.Label(name_row,text="  （留空自动命名）",foreground="#64748b").pack(side="left")
        foot=ttk.Frame(body)
        foot.pack(fill="x",pady=(3,0))
        ttk.Button(foot,text="全画面",command=self.full_frame).pack(side="left")
        ttk.Button(foot,text="恢复居中裁剪框",command=self.reset_rect).pack(side="left",padx=6)
        ttk.Button(foot,text="取消",command=self.cancel).pack(side="right")
        ttk.Button(foot,text="下一步：导出设置" if merge_mode else "保存任务",style="Accent.TButton",command=self.save).pack(side="right",padx=8)

        self.canvas.bind("<Motion>",self.cursor)
        self.canvas.bind("<ButtonPress-1>",self.drag_start,add="+")
        self.canvas.bind("<B1-Motion>",self.drag_move)
        self.canvas.bind("<ButtonRelease-1>",self.drag_end)
        self.protocol("WM_DELETE_WINDOW",self.cancel)
        self.bind("<Escape>",lambda e:self.cancel())
        # 新片段及首次打开的合并草稿恢复上次结果；重新编辑旧任务则保留任务本身的裁剪。
        if task.crop is not None:
            self.show_crop()
        elif restore_memory and self.crop_store.last is not None:
            self.region=self.crop_store.resolve(self.crop_store.last,self.crop_source_size)
            self.show_crop()
        elif new_task:
            self.reset_rect()
        else:
            self.full_frame()
        self.refresh_effects()
        self.show_properties()
        self.preview.bind_playback_keys(self)
        self.deiconify()
        self.update_idletasks()
        self.lift()
        self.canvas.focus_set()
        try: self.grab_set()
        except tk.TclError: pass

    def update_active_status(self):
        if self.selected is None:
            self.active_var.set("")
        elif effect_active(self.effects[self.selected],self.preview.position):
            self.active_var.set("当前帧：效果生效")
        else:
            self.active_var.set("当前帧：效果未生效（框仍可编辑）")

    def current_region(self):
        if self.selected is not None:
            return self.effects[self.selected].region
        return self.region

    def draw(self,rect):
        self.rect=rect
        x1,y1,x2,y2=rect
        crop_mode=self.selected is None
        color="#4be0a6" if crop_mode else "#ffb84e" if self.effects[self.selected].kind=="mosaic" else "#80c7ff"
        for item,coords in zip(self.shades,((0,0,self.pw,y1),(0,y2,self.pw,self.ph),
                                          (0,y1,x1,y2),(x2,y1,self.pw,y2))):
            self.canvas.coords(item,*coords)
            self.canvas.itemconfigure(item,state="normal" if crop_mode else "hidden")
        self.canvas.coords(self.box,*rect)
        self.canvas.itemconfigure(self.box,outline=color)
        for key,(x,y) in handles(rect).items():
            self.canvas.coords(self.control_points[key],x-4,y-4,x+4,y+4)
            self.canvas.itemconfigure(self.control_points[key],fill=color)
        self.canvas.tag_raise("crop_overlay")

    def paint(self,rect,snap=False):
        region=preview_to_source(rect,self.preview.size,(self.info.width,self.info.height))
        if self.selected is None:
            self.region=region
        else:
            self.effects[self.selected].region=region
        if snap: rect=source_to_preview(region,self.preview.size,(self.info.width,self.info.height))
        self.draw(rect)
        x,y,w,h=region
        label="保留区域" if self.selected is None else ("打码区域" if self.effects[self.selected].kind=="mosaic" else "文字区域")
        self.coords.set(f"{label} · X {x}   Y {y}   {w} × {h} 像素")
        if self.selected is not None: self.refresh_preview()

    def refresh_preview(self):
        # 使用当前原始预览帧马上更新效果；最终导出仍由 FFmpeg 在原始分辨率处理。
        if self.preview.last_png is not None and self.preview.frame_valid:
            try: self.preview._show_png(self.preview.last_png)
            except Exception as exc:
                self.preview.status.set(f"效果预览失败：{str(exc)[:150]}")

    def show_crop(self):
        self.selected=None
        if self.region is None:
            self.draw((0,0,self.pw,self.ph))
            self.coords.set(f"原始全画面 · {self.info.width} × {self.info.height} 像素")
        else:
            self.region=normalize_crop(self.region,self.crop_source_size)
            self.draw(source_to_preview(self.region,self.preview.size,self.crop_source_size))
            x,y,w,h=self.region
            self.coords.set(f"保留区域 · X {x}   Y {y}   {w} × {h} 像素")

    def refresh_crop_presets(self):
        for child in self.preset_grid.winfo_children():
            child.destroy()
        self.last_crop_btn.configure(state="normal" if self.crop_store.last is not None else "disabled")
        self.manage_crop_btn.configure(state="normal" if self.crop_store.presets else "disabled")
        if not self.crop_store.presets:
            ttk.Label(self.preset_grid,text="调整裁剪框后可保存为预设（最多 6 个）。",foreground="#64748b").grid(row=0,column=0,columnspan=3,sticky="w")
            return
        for col in range(3):
            self.preset_grid.columnconfigure(col,weight=1)
        for i,preset in enumerate(self.crop_store.presets):
            region=self.crop_store.resolve(preset,self.crop_source_size)
            if region is None:
                label="全画面"
            else:
                x,y,w,h=region
                label=f"X{x} Y{y}  {w}×{h}"
            ttk.Button(self.preset_grid,text=preset["name"]+"\n"+label,
                       command=lambda p=preset:self.apply_crop_preset(p)).grid(row=i//3,column=i%3,padx=2,pady=2,sticky="ew")
        self.preview.bind_playback_keys(self.preset_grid)

    def apply_crop_preset(self,preset):
        if not self.apply_settings(quiet=True):
            return
        self.preview.pause()
        self.anchor=self.drag_rect=self.mode=None
        self.region=self.crop_store.resolve(preset,self.crop_source_size)
        self.show_crop()
        self.refresh_effects()
        self.show_properties()
        self.refresh_preview()

    def restore_last_crop(self):
        if self.crop_store.last is not None:
            self.apply_crop_preset(self.crop_store.last)

    def save_crop_preset(self):
        # 始终保存全局裁剪框，不把当前选中的马赛克/文字范围误存为裁剪。
        names=[p["name"] for p in self.crop_store.presets]
        used={name.casefold() for name in names}
        default=next((f"预设{i}" for i in range(1,7) if f"预设{i}".casefold() not in used),"")
        name=simpledialog.askstring("保存裁剪预设",
                  "输入预设名称（最多 14 个字符）。\n同名可覆盖，最多保存 6 个。",initialvalue=default,parent=self)
        if name is None:
            return
        try:
            name=self.crop_store.name(name)
            if name.casefold() in used and not messagebox.askyesno("覆盖预设",f"覆盖「{name}」的裁剪坐标？",parent=self):
                return
            self.crop_store.save_preset(name,self.region,self.crop_source_size)
            self.refresh_crop_presets()
        except (ValueError,OSError) as exc:
            messagebox.showwarning("保存裁剪预设",str(exc),parent=self)

    def delete_crop_preset(self):
        if not self.crop_store.presets:
            return
        dialog=tk.Toplevel(self)
        dialog.title("删除裁剪预设")
        dialog.transient(self)
        dialog.resizable(False,False)
        body=ttk.Frame(dialog,padding=12)
        body.pack(fill="both",expand=True)
        ttk.Label(body,text="选择需要删除的预设：").pack(anchor="w")
        choices=tk.Listbox(body,width=35,height=min(6,len(self.crop_store.presets)),exportselection=False)
        choices.pack(fill="x",pady=6)
        for p in self.crop_store.presets:
            choices.insert("end",p["name"])
        choices.selection_set(0)
        def close():
            dialog.destroy()
            try:self.grab_set()
            except tk.TclError:pass
        def remove():
            selected=choices.curselection()
            if not selected:
                return
            name=choices.get(selected[0])
            if not messagebox.askyesno("删除预设",f"确认删除「{name}」？",parent=dialog):
                return
            try:
                self.crop_store.remove_preset(name)
                self.refresh_crop_presets()
            except OSError as exc:
                messagebox.showwarning("删除预设",str(exc),parent=dialog)
                return
            close()
        buttons=ttk.Frame(body)
        buttons.pack(fill="x")
        ttk.Button(buttons,text="删除",command=remove).pack(side="right")
        ttk.Button(buttons,text="取消",command=close).pack(side="right",padx=6)
        dialog.protocol("WM_DELETE_WINDOW",close)
        dialog.bind("<Escape>",lambda e:close())
        dialog.grab_set()
        choices.focus_set()
        self.wait_window(dialog)

    def select_crop(self):
        if not self.apply_settings(quiet=True): return
        self.show_crop()
        self.refresh_effects()
        self.show_properties()
        self.refresh_preview()

    def reset_rect(self):
        if self.selected is not None and not self.apply_settings(quiet=True): return
        self.selected=None
        self.anchor=self.drag_rect=self.mode=None
        self.paint((self.pw*.1,self.ph*.1,self.pw*.9,self.ph*.9),snap=True)
        if hasattr(self,"effects_tree"):
            self.refresh_effects()
            self.show_properties()

    def full_frame(self):
        if self.selected is not None and not self.apply_settings(quiet=True): return
        self.selected=None
        self.anchor=self.drag_rect=self.mode=None
        self.region=None
        self.show_crop()
        if hasattr(self,"effects_tree"):
            self.refresh_effects()
            self.show_properties()

    def refresh_effects(self):
        self._sync=True
        try:
            for node in self.effects_tree.get_children(): self.effects_tree.delete(node)
            for i,e in enumerate(self.effects):
                kind=f"{i+1}. "+("马赛克" if e.kind=="mosaic" else "文字")
                span="整张截图" if e.start is None else f"{format_time(e.start)} – {format_time(e.end)}"
                self.effects_tree.insert("","end",iid=str(i),values=(kind,span))
            if self.selected is not None:
                self.effects_tree.selection_set(str(self.selected))
                self.effects_tree.see(str(self.selected))
        finally:
            self._sync=False

    def add_effect(self,kind):
        if Image is None:
            messagebox.showwarning("缺少依赖","请在当前 Python / Conda 环境执行：\npip install pillow\n然后重新启动脚本。",parent=self)
            return
        if not self.apply_settings(quiet=True): return
        if kind=="text":
            try: default_font_file()
            except RuntimeError as exc:
                messagebox.showwarning("文字字体",str(exc),parent=self)
                return
        self.preview.pause()
        # 默认放在裁剪保留区内，避免新增效果位于最终输出画面之外。
        x,y,w,h=self.region or (0,0,self.info.width,self.info.height)
        rw,rh=(w*.34,h*.23) if kind=="mosaic" else (w*.75,h*.24)
        rect=normalize_crop((x+(w-rw)/2,y+(h-rh)/2,rw,rh),(self.info.width,self.info.height))
        a,b=(None,None) if self.task.end is None else (self.task.start,self.task.end)
        self.effects.append(VisualEffect(kind,rect,a,b,block=20,text="输入文字" if kind=="text" else "",
                                          font_size=max(8,min(500,round(h*.075)))))
        self.activate_effect(len(self.effects)-1)
        if kind=="text":
            self.text_input.focus_set()
            self.text_input.tag_add("sel","1.0","end-1c")

    def activate_effect(self,index):
        self.selected=index
        self.refresh_effects()
        self.show_properties()
        self.paint(source_to_preview(self.effects[index].region,self.preview.size,(self.info.width,self.info.height)),snap=True)

    def select_effect(self,event=None):
        if self._sync:return
        chosen=self.effects_tree.selection()
        if not chosen: return
        index=int(chosen[0])
        if index==self.selected:return
        if not self.apply_settings(quiet=True):
            self.refresh_effects()
            return
        self.activate_effect(index)

    def remove_effect(self):
        if self.selected is None:return
        del self.effects[self.selected]
        self.selected=None
        self.show_crop()
        self.refresh_effects()
        self.show_properties()
        self.refresh_preview()

    def move_effect(self,delta):
        if self.selected is None or not self.apply_settings(quiet=True): return
        index=self.selected
        new=index+delta
        if not 0<=new<len(self.effects): return
        self.effects[index],self.effects[new]=self.effects[new],self.effects[index]
        self.activate_effect(new)

    def show_properties(self):
        for child in (self.start_row,self.end_row,self.time_tip,self.active_label,self.mosaic_row,self.text_row,self.apply_btn,self.empty_tip):
            child.pack_forget()
        self._time_marks={}
        if self.selected is None:
            self.empty_tip.pack(anchor="w")
            return
        e=self.effects[self.selected]
        if self.task.end is not None:
            for key,var,value in (("start",self.start_var,e.start),("end",self.end_var,e.end)):
                var.set(format_time(value))
                self._time_marks[key]=(var.get(),value)
            self.start_row.pack(fill="x",pady=(1,3))
            self.end_row.pack(fill="x",pady=(0,3))
            self.time_tip.pack(anchor="w",pady=(0,5))
        if e.kind=="mosaic":
            self.block_var.set(str(e.block))
            self.mosaic_row.pack(fill="x")
        else:
            self.text_input.delete("1.0","end")
            self.text_input.insert("1.0",e.text)
            self.font_var.set(str(e.font_size))
            self.color_var.set(e.color)
            self.color_chip.configure(bg=e.color)
            self.text_row.pack(fill="x")
        self.active_label.pack(anchor="w",pady=(4,0))
        self.update_active_status()
        self.apply_btn.pack(fill="x",pady=(6,0))

    def choose_color(self):
        choice=colorchooser.askcolor(color=self.color_var.get(),parent=self,title="文字颜色")[1]
        if choice:
            self.color_var.set(choice)
            self.color_chip.configure(bg=choice)

    def mark_effect(self,which):
        if self.selected is None or self.task.end is None:return
        self.preview.pause()
        value=self.preview.position
        if which=="end": value=min(self.task.end,value+self.info.step)
        var=self.start_var if which=="start" else self.end_var
        var.set(format_time(value))
        self._time_marks[which]=(var.get(),value)

    def read_effect_time(self,key,var):
        saved=self._time_marks.get(key)
        return saved[1] if saved and saved[0]==var.get() else parse_time(var.get())

    def apply_settings(self,quiet=False):
        if self.selected is None:return True
        e=replace(self.effects[self.selected])
        try:
            if self.task.end is not None:
                e.start=self.read_effect_time("start",self.start_var)
                e.end=self.read_effect_time("end",self.end_var)
                # 输入时间仅显示毫秒，允许与片段边界相差不足半毫秒。
                if abs(e.start-self.task.start)<.00051: e.start=self.task.start
                if abs(e.end-self.task.end)<.00051: e.end=self.task.end
            if e.kind=="mosaic":
                e.block=int(self.block_var.get())
            else:
                e.text=self.text_input.get("1.0","end-1c")
                e.font_size=int(self.font_var.get())
                e.color=self.color_var.get()
            validate_effect(e,self.task,self.info)
        except (ValueError,TypeError) as exc:
            messagebox.showwarning("效果属性",str(exc),parent=self)
            return False
        self.effects[self.selected]=e
        if not quiet:self.refresh_effects()
        self.update_active_status()
        self.refresh_preview()
        return True

    def cursor(self,event):
        mode=self.mode or hit_test(self.rect,event.x,event.y)
        names={"move":"fleur","w":"sb_h_double_arrow","e":"sb_h_double_arrow",
               "n":"sb_v_double_arrow","s":"sb_v_double_arrow",
               "nw":"top_left_corner","ne":"top_right_corner",
               "sw":"bottom_left_corner","se":"bottom_right_corner"}
        try: self.canvas.configure(cursor=names.get(mode,"arrow"))
        except tk.TclError: self.canvas.configure(cursor="crosshair" if mode else "arrow")

    def drag_start(self,event):
        mode=hit_test(self.rect,event.x,event.y)
        if mode:
            self.preview.pause()
            self.anchor=(event.x,event.y)
            self.drag_rect=self.rect
            self.mode=mode
            self.cursor(event)

    def drag_move(self,event):
        if self.anchor is None: return
        rect=adjust_rect(self.drag_rect,self.mode,event.x-self.anchor[0],event.y-self.anchor[1],self.preview.size)
        try: self.paint(rect)
        except ValueError: pass

    def drag_end(self,event):
        if self.anchor is None: return
        if (event.x,event.y)!=self.anchor:
            self.drag_move(event)
            if self.current_region() is not None:
                self.paint(self.rect,snap=True)
        self.anchor=self.drag_rect=self.mode=None
        self.cursor(event)

    def save(self):
        if not self.apply_settings(quiet=True):return
        name=self.name_var.get().strip() or auto_name(self.info,self.task.start,self.task.end)
        result=ClipTask(name,self.task.start,self.task.end,self.region,[replace(e) for e in self.effects])
        try:
            output_name(result,self.info,"jpg" if result.end is None else "mp4")
            validate_task(result,self.info)
        except ValueError as exc:
            messagebox.showwarning("任务配置",str(exc),parent=self)
            return
        # 纯时间剪辑默认全画面，不覆盖历史空间裁剪记忆。
        if self.operation!="剪辑" or result.crop is not None:
            try:
                self.crop_store.remember(result.crop,self.crop_source_size)
            except (OSError,ValueError) as exc:
                append_log(f"保存裁剪记忆失败：{exc}")
                messagebox.showwarning("裁剪记忆",f"任务已保存，但无法记忆裁剪框：{exc}",parent=self)
        self.result=result
        self.close()

    def cancel(self):
        self.result=None
        self.close()

    def close(self):
        self.preview.shutdown()
        try: self.grab_release()
        except tk.TclError: pass
        self.destroy()


# ======================== 格式转换窗口 ========================

class ConversionWindow(tk.Toplevel):
    """独立格式转换工作台，和片段编辑任务互不影响。"""

    def __init__(self,app,source=""):
        super().__init__(app.root)
        self.withdraw()
        self.app=app
        self.transient(app.root)
        self.title("媒体格式转换 · 单文件 / 批量")
        self.configure(bg=BG)
        self.source_var=tk.StringVar(master=self,value=str(source or ""))
        self.output_var=tk.StringVar(master=self)
        self.mode_var=tk.StringVar(master=self,value="自动混合")
        self.video_var=tk.StringVar(master=self,value="mp4")
        self.image_var=tk.StringVar(master=self,value="jpg")
        self.recursive_var=tk.BooleanVar(master=self,value=False)
        self.replace_source_var=tk.BooleanVar(master=self,value=False)
        self.reencode_var=tk.BooleanVar(master=self,value=False)
        self.keep_audio_var=tk.BooleanVar(master=self,value=False)
        self.overwrite_var=tk.BooleanVar(master=self,value=False)
        self.fps_var=tk.StringVar(master=self)
        self.width_var=tk.StringVar(master=self)
        self.crf_var=tk.StringVar(master=self,value="18")
        self.quality_var=tk.StringVar(master=self,value="95")
        self.hint_var=tk.StringVar(master=self)
        self.state_var=tk.StringVar(master=self,value="请选择文件或文件夹")
        self.events=queue.Queue()
        self.runner=None
        self.output=None
        self.jobs=[]
        self.closing=False
        self._closed=False
        self._poll_id=None
        self.control_widgets=[]
        sw,sh=self.winfo_screenwidth(),self.winfo_screenheight()
        self.geometry(f"{min(950,max(720,sw-80))}x{min(730,max(590,sh-80))}")
        self.minsize(min(740,sw-45),min(570,sh-55))

        body=ttk.Frame(self,padding=13)
        body.pack(fill="both",expand=True)
        ttk.Label(body,text="媒体格式转换",style="Heading.TLabel").pack(anchor="w")
        ttk.Label(body,text="支持视频、动图和图片的整文件转换；不需要先打开视频或设置裁剪区域。",
                  foreground="#64748b",wraplength=780).pack(anchor="w",pady=(2,8))

        form=ttk.Labelframe(body,text="输入和输出",padding=9)
        form.pack(fill="x")
        form.columnconfigure(1,weight=1)
        ttk.Label(form,text="输入路径").grid(row=0,column=0,sticky="w",padx=(0,8),pady=3)
        entry=ttk.Entry(form,textvariable=self.source_var)
        entry.grid(row=0,column=1,sticky="ew",pady=3)
        self.control_widgets.append(entry)
        b=ttk.Button(form,text="单文件…",command=self.browse_file)
        b.grid(row=0,column=2,padx=(6,3),pady=3); self.control_widgets.append(b)
        b=ttk.Button(form,text="文件夹…",command=self.browse_folder)
        b.grid(row=0,column=3,pady=3); self.control_widgets.append(b)
        ttk.Label(form,text="输出路径").grid(row=1,column=0,sticky="w",padx=(0,8),pady=3)
        self.output_entry=ttk.Entry(form,textvariable=self.output_var)
        self.output_entry.grid(row=1,column=1,sticky="ew",pady=3)
        self.output_button=ttk.Button(form,text="选择目录…",command=self.browse_destination)
        self.output_button.grid(row=1,column=2,padx=(6,3),pady=3)
        self.auto_button=ttk.Button(form,text="默认位置",command=lambda:self.output_var.set(""))
        self.auto_button.grid(row=1,column=3,pady=3)
        self.hint_label=ttk.Label(form,textvariable=self.hint_var,foreground="#64748b",wraplength=760)
        self.hint_label.grid(row=2,column=0,columnspan=4,sticky="w",pady=(1,3))

        types=ttk.Frame(form)
        types.grid(row=3,column=0,columnspan=4,sticky="ew",pady=(3,4))
        ttk.Label(types,text="转换类型").pack(side="left",padx=(0,6))
        self.mode_box=ttk.Combobox(types,textvariable=self.mode_var,values=tuple(CONVERT_MODES),width=16,state="readonly")
        self.mode_box.pack(side="left",padx=(0,14))
        self.mode_box.bind("<<ComboboxSelected>>",lambda event:self.sync_controls())
        ttk.Label(types,text="视频输出").pack(side="left",padx=(0,6))
        self.video_box=ttk.Combobox(types,textvariable=self.video_var,values=VIDEO_OUTPUTS,width=7,state="readonly")
        self.video_box.pack(side="left",padx=(0,14))
        self.video_box.bind("<<ComboboxSelected>>",lambda event:self.sync_controls())
        ttk.Label(types,text="图片输出").pack(side="left",padx=(0,6))
        self.image_box=ttk.Combobox(types,textvariable=self.image_var,values=IMAGE_OUTPUTS,width=7,state="readonly")
        self.image_box.pack(side="left")
        self.image_box.bind("<<ComboboxSelected>>",lambda event:self.sync_controls())

        opt=ttk.Frame(form)
        opt.grid(row=4,column=0,columnspan=4,sticky="ew",pady=(1,2))
        c=ttk.Checkbutton(opt,text="包含子文件夹",variable=self.recursive_var)
        c.pack(side="left",padx=(0,10)); self.control_widgets.append(c)
        c=ttk.Checkbutton(opt,text="同格式也重新编码",variable=self.reencode_var)
        c.pack(side="left",padx=(0,10)); self.control_widgets.append(c)
        self.overwrite_check=ttk.Checkbutton(opt,text="覆盖同名输出",variable=self.overwrite_var)
        self.overwrite_check.pack(side="left",padx=(0,10))
        self.control_widgets.append(self.overwrite_check)
        self.replace_check=ttk.Checkbutton(opt,text="覆盖源文件（删除旧格式）",
                                           variable=self.replace_source_var,command=self.sync_controls)
        self.replace_check.pack(side="left")
        self.control_widgets.append(self.replace_check)
        audio_row=ttk.Frame(form)
        audio_row.grid(row=5,column=0,columnspan=4,sticky="ew",pady=(1,0))
        self.keep_audio_check=ttk.Checkbutton(audio_row,text="导出保留原声",variable=self.keep_audio_var)
        self.keep_audio_check.pack(side="left",padx=(0,8))
        ttk.Label(audio_row,text="默认静音；GIF 不支持音频。重名自动添加 output_。",foreground="#64748b").pack(side="left")

        quality=ttk.Labelframe(body,text="质量设置（默认保留分辨率和原视频时间）",padding=7)
        quality.pack(fill="x",pady=(8,6))
        ttk.Label(quality,text="GIF 帧率").pack(side="left")
        self.fps_entry=ttk.Entry(quality,textvariable=self.fps_var,width=6)
        self.fps_entry.pack(side="left",padx=(4,8))
        ttk.Label(quality,text="GIF 最大宽度").pack(side="left")
        self.width_entry=ttk.Entry(quality,textvariable=self.width_var,width=7)
        self.width_entry.pack(side="left",padx=(4,8))
        ttk.Label(quality,text="视频 CRF").pack(side="left")
        self.crf_entry=ttk.Entry(quality,textvariable=self.crf_var,width=5)
        self.crf_entry.pack(side="left",padx=(4,8))
        ttk.Label(quality,text="JPG/WebP 质量").pack(side="left")
        self.quality_entry=ttk.Entry(quality,textvariable=self.quality_var,width=5)
        self.quality_entry.pack(side="left",padx=4)
        ttk.Label(quality,text="GIF 留空=原始",foreground="#64748b").pack(side="left",padx=(6,0))

        list_box=ttk.Frame(body)
        list_box.pack(fill="both",expand=True,pady=(2,6))
        cols=("source","target","status")
        self.tree=ttk.Treeview(list_box,columns=cols,show="headings",height=7)
        for col,label,width,minimum in (("source","输入文件",270,100),("target","输出文件",310,100),("status","状态",160,120)):
            self.tree.heading(col,text=label)
            self.tree.column(col,width=width,minwidth=minimum,stretch=col!="status")
        scrollbar=ttk.Scrollbar(list_box,orient="vertical",command=self.tree.yview)
        self.tree.configure(yscrollcommand=scrollbar.set)
        scrollbar.pack(side="right",fill="y")
        self.tree.pack(side="left",fill="both",expand=True)
        self.tree.bind("<Double-1>",self.show_job_detail)
        self.errors={}

        self.progress=ttk.Progressbar(body,mode="determinate",maximum=1)
        self.progress.pack(fill="x")
        ttk.Label(body,textvariable=self.state_var,foreground=NAVY).pack(anchor="w",pady=(3,5))

        actions=ttk.Frame(body)
        actions.pack(fill="x",pady=(0,6))
        self.start_button=ttk.Button(actions,text="开始转换",style="Accent.TButton",command=self.start)
        self.start_button.pack(side="left")
        self.cancel_button=ttk.Button(actions,text="停止",command=self.cancel,state="disabled")
        self.cancel_button.pack(side="left",padx=6)
        self.folder_button=ttk.Button(actions,text="打开输出目录",command=self.open_output)
        self.folder_button.pack(side="left")
        ttk.Button(actions,text="返回编辑工作台",command=self.close).pack(side="right")
        self.log_widget=tk.Text(body,height=4,wrap="none",state="disabled",bg="#202e3c",fg="#dde7ed",
                                font=("Consolas" if os.name=="nt" else "TkFixedFont",9),
                                borderwidth=0,padx=7,pady=5)
        self.log_widget.pack(fill="x")
        self.source_var.trace_add("write",lambda *_:self.update_hint())
        self.output_var.trace_add("write",lambda *_:self.update_hint())
        self.protocol("WM_DELETE_WINDOW",self.close)
        self.bind("<Escape>",lambda event:self.close())
        self.sync_controls()
        self._poll_id=self.after(50,self.poll)
        self.deiconify()
        self.update_idletasks()
        self.lift()
        try:self.grab_set()
        except tk.TclError:pass
        entry.focus_set()

    def log(self,text):
        append_log("[格式转换] "+str(text))
        if sys.stdout is not None:
            try:print("[格式转换] "+str(text),flush=True)
            except (UnicodeError,OSError):pass
        self.log_widget.configure(state="normal")
        self.log_widget.insert("end",str(text).rstrip()+"\n")
        if int(self.log_widget.index("end-1c").split(".")[0])>350:
            self.log_widget.delete("1.0","100.0")
        self.log_widget.see("end")
        self.log_widget.configure(state="disabled")

    def update_hint(self):
        try:
            path=clean_path(self.source_var.get())
        except (ValueError,OSError):
            self.hint_var.set("单文件默认输出至原目录；文件夹默认输出到其 output 子目录。")
            return
        if self.replace_source_var.get():
            self.hint_var.set("危险操作：转换结果写入原目录；新格式成功生成后删除原文件。")
        elif self.output_var.get().strip():
            self.hint_var.set("自定义输出："+self.output_var.get().strip())
        else:
            self.hint_var.set("默认输出："+str(default_conversion_output(path)))

    def sync_controls(self):
        running=self.runner is not None
        for w in self.control_widgets:w.configure(state="disabled" if running else "normal")
        inplace=self.replace_source_var.get()
        for w in (self.output_entry,self.output_button,self.auto_button,self.overwrite_check):
            w.configure(state="disabled" if running or inplace else "normal")
        mode=CONVERT_MODES.get(self.mode_var.get(),"auto")
        video_enabled=mode!="image" and not running
        image_enabled=mode!="video" and not running
        self.mode_box.configure(state="disabled" if running else "readonly")
        self.video_box.configure(state="readonly" if video_enabled else "disabled")
        audio_available=mode!="image" and self.video_var.get()!="gif"
        if not audio_available:self.keep_audio_var.set(False)
        self.keep_audio_check.configure(state="normal" if audio_available and not running else "disabled")
        self.image_box.configure(state="readonly" if image_enabled else "disabled")
        for w in (self.fps_entry,self.width_entry):
            w.configure(state="normal" if video_enabled and self.video_var.get()=="gif" else "disabled")
        self.crf_entry.configure(state="normal" if video_enabled and self.video_var.get() in ("mp4","mov","mkv","webm") else "disabled")
        self.quality_entry.configure(state="normal" if image_enabled and self.image_var.get() in ("jpg","webp") else "disabled")
        self.start_button.configure(state="disabled" if running else "normal")
        self.cancel_button.configure(state="normal" if running else "disabled")
        self.update_hint()

    def browse_file(self):
        patterns=" ".join("*"+ext for ext in sorted(VIDEO_INPUT_EXTS|IMAGE_INPUT_EXTS))
        name=filedialog.askopenfilename(parent=self,title="选择媒体文件",
                                        filetypes=[("图片、视频和动图",patterns),("所有文件","*.*")])
        if name:self.source_var.set(name)

    def browse_folder(self):
        name=filedialog.askdirectory(parent=self,title="选择媒体文件夹")
        if name:self.source_var.set(name)

    def browse_destination(self):
        name=filedialog.askdirectory(parent=self,title="指定输出目录")
        if name:self.output_var.set(name)

    def show_job_detail(self,event=None):
        selection=self.tree.selection()
        if not selection:return
        i=int(selection[0])-1
        if not 0<=i<len(self.jobs):return
        job=self.jobs[i]
        messagebox.showinfo("转换任务",f"输入：{job.source}\n输出：{job.target}\n状态：{self.tree.set(selection[0],'status')}"
                            +(f"\n\n错误：{self.errors[i+1]}" if i+1 in self.errors else ""),parent=self)

    def start(self):
        if self.runner:return
        try:
            source=clean_path(self.source_var.get())
            if not source.exists():raise FileNotFoundError(f"输入不存在：{source}")
            destination=self.output_var.get()
            mode=CONVERT_MODES[self.mode_var.get()]
            vf,img=self.video_var.get(),self.image_var.get()
            recursive=self.recursive_var.get()
            inplace=self.replace_source_var.get()
            overwrite=self.overwrite_var.get() and not inplace
            gif_enabled=mode!="image" and vf=="gif"
            crf_enabled=mode!="image" and vf in ("mp4","mov","mkv","webm")
            quality_enabled=mode!="video" and img in ("jpg","webp")
            options=ConversionOptions(
                fps=int(self.fps_var.get()) if gif_enabled and self.fps_var.get().strip() else None,
                gif_width=int(self.width_var.get()) if gif_enabled and self.width_var.get().strip() else None,
                crf=int(self.crf_var.get()) if crf_enabled else 18,
                image_quality=int(self.quality_var.get()) if quality_enabled else 95,
                overwrite=overwrite,reencode_same=self.reencode_var.get(),overwrite_source=inplace,
                keep_audio=mode!="image" and vf!="gif" and self.keep_audio_var.get())
            check_conversion_options(options)
        except (ValueError,OSError,KeyError) as exc:
            messagebox.showwarning("转换设置",str(exc),parent=self)
            return
        if inplace:
            if self.app.info is not None:
                loaded=self.app.info.path.resolve()
                if source==loaded or (source.is_dir() and _within(loaded,source)):
                    messagebox.showwarning("当前视频正在编辑","选中的输入包含当前编辑的视频。为防止已标记片段失效，请先换一个视频或重新启动程序再执行源文件覆盖。",parent=self)
                    return
            msg=(f"你选择了覆盖源文件：\n{source}\n\n"
                 "相同后缀：在重新编码或移除音轨时原地替换。\n"
                 "不同后缀：成功生成新格式文件后删除旧格式文件。\n"
                 "输出目录设置将被忽略。转换失败或取消时未完成的源文件会保留。")
            if mode!="image" and not options.keep_audio:msg+="\n注意：视频将移除原始音轨，覆盖后无法通过本程序恢复。"
            if recursive and source.is_dir():msg+="\n已启用递归，子文件夹也会被处理。"
            if not messagebox.askyesno("确认覆盖/删除源文件",msg+"\n\n确定继续？",icon="warning",parent=self):return
        elif overwrite:
            if not messagebox.askyesno("覆盖已存在的输出文件","允许替换同名输出文件，但不会覆盖本次输入文件。继续？",parent=self):return
        self.jobs=[]
        self.errors={}
        self.output=None
        for item in self.tree.get_children():self.tree.delete(item)
        self.progress.configure(value=0,maximum=1)
        self.state_var.set("正在扫描输入文件……")
        self.runner=ExportRunner(lambda line:self.events.put(("log",line)))
        runner=self.runner
        ffmpeg_path=self.app.ffmpeg_var.get()
        self.sync_controls()
        def work():
            try:
                output,jobs,ignored=plan_conversion(source,destination,mode,vf,img,recursive,overwrite,inplace,runner.check)
                self.events.put(("plan",(output,jobs,ignored)))
                ok,failed=convert_batch(jobs,options,runner,ffmpeg_path,
                    lambda i,job,status,error:self.events.put(("status",(i,status,error))))
                self.events.put(("done",(ok,failed)))
            except ExportCancelled as exc:self.events.put(("cancelled",str(exc)))
            except Exception as exc:self.events.put(("error",str(exc)))
        threading.Thread(target=work,daemon=True).start()

    def cancel(self):
        if self.runner:
            self.runner.cancel()
            self.cancel_button.configure(state="disabled")
            self.state_var.set("正在停止，已完成文件保留……")

    def poll(self):
        if self._closed:return
        for _ in range(120):
            try:kind,value=self.events.get_nowait()
            except queue.Empty:break
            if kind=="log": self.log(value)
            elif kind=="plan":
                self.output,self.jobs,ignored=value
                self.progress.configure(maximum=len(self.jobs),value=0)
                for i,job in enumerate(self.jobs,1):
                    self.tree.insert("","end",iid=str(i),values=(job.source.name,job.target.name,"等待"))
                self.log(f"共 {len(self.jobs)} 个待转换文件；忽略 {ignored} 个非目标类型文件。输出：{self.output}")
                self.state_var.set(f"0/{len(self.jobs)}　等待转换")
            elif kind=="status":
                i,status,error=value
                if self.tree.exists(str(i)):
                    self.tree.set(str(i),"status",status)
                    self.tree.see(str(i))
                if error:self.errors[i]=error
                if status!="转换中":self.progress.configure(value=i)
                self.state_var.set(f"{i}/{len(self.jobs)}　{status}：{self.jobs[i-1].source.name}")
            elif kind in ("done","error","cancelled"):
                self.runner=None
                self.sync_controls()
                if kind=="done":
                    ok,failed=value
                    msg=f"已完成：成功 {len(ok)} 个，失败 {len(failed)} 个。"
                    if failed:msg+=" 双击失败任务查看原因。"
                elif kind=="cancelled":msg="已停止转换，已完成的文件保留。"
                else:msg="转换失败："+value
                self.state_var.set(msg)
                self.log(msg)
                if self.closing:
                    self.finish_close()
                    return
                if kind=="error":messagebox.showerror("转换失败",value,parent=self)
                elif kind=="done":messagebox.showinfo("转换完成",msg,parent=self)
        self._poll_id=self.after(50,self.poll)

    def open_output(self):
        try:
            if self.output is not None:folder=self.output
            elif self.replace_source_var.get():
                path=clean_path(self.source_var.get())
                folder=path if path.is_dir() else path.parent
            elif self.output_var.get().strip():folder=clean_path(self.output_var.get())
            else:folder=default_conversion_output(self.source_var.get())
            if not folder.is_dir():
                raise FileNotFoundError("输出目录尚未生成。")
            if os.name=="nt":os.startfile(str(folder))
            elif sys.platform=="darwin":subprocess.Popen(["open",str(folder)])
            else:subprocess.Popen(["xdg-open",str(folder)])
        except (OSError,ValueError) as exc:messagebox.showwarning("打开输出目录",str(exc),parent=self)

    def close(self):
        if self.runner:
            if messagebox.askyesno("转换尚未完成","停止当前任务并返回编辑工作台？",parent=self):
                self.closing=True
                self.cancel()
            return
        self.finish_close()

    def finish_close(self):
        self._closed=True
        if self._poll_id is not None:
            try:self.after_cancel(self._poll_id)
            except tk.TclError:pass
        try:self.grab_release()
        except tk.TclError:pass
        self.destroy()


# ======================== 合并设置窗口 ========================

class MergeDialog(tk.Toplevel):
    """只选择、排序合并片段；正式输出参数在整体画面编辑后设置。"""

    def __init__(self,app):
        super().__init__(app.root)
        self.withdraw()
        self.app=app
        self.info=app.info
        self.transient(app.root)
        self.title("合并多个裁剪片段")
        self.configure(bg=BG)
        self.result=None
        self.rows=[(ClipTask(t.name,t.start,t.end,t.crop,[replace(e) for e in t.effects]),True)
                   for t in app.tasks if t.end is not None]
        self.summary=tk.StringVar(master=self)
        sw,sh=self.winfo_screenwidth(),self.winfo_screenheight()
        self.geometry(f"{min(890,max(650,sw-80))}x{min(510,max(370,sh-80))}")
        self.minsize(min(650,sw-45),min(350,sh-45))

        body=ttk.Frame(self,padding=13)
        body.pack(fill="both",expand=True)
        ttk.Label(body,text="合并多个视频片段",style="Heading.TLabel").pack(anchor="w")
        ttk.Label(body,text="点击“参与”列勾选片段，选中行后上移或下移。按照从上到下的顺序拼接，截图自动排除。",
                  foreground="#64748b",wraplength=750).pack(anchor="w",pady=(3,8))
        tools=ttk.Frame(body)
        tools.pack(fill="x",pady=(0,5))
        ttk.Button(tools,text="全选",command=lambda:self.select_all(True)).pack(side="left")
        ttk.Button(tools,text="取消全选",command=lambda:self.select_all(False)).pack(side="left",padx=4)
        ttk.Button(tools,text="切换参与",command=self.toggle_highlight).pack(side="left")
        ttk.Button(tools,text="↑ 上移",command=lambda:self.move(-1)).pack(side="left",padx=(10,4))
        ttk.Button(tools,text="↓ 下移",command=lambda:self.move(1)).pack(side="left")
        ttk.Button(tools,text="按原视频时间排序",command=self.sort_time).pack(side="right")

        list_box=ttk.Frame(body)
        list_box.pack(fill="both",expand=True)
        cols=("use","order","name","time","size")
        self.tree=ttk.Treeview(list_box,columns=cols,show="headings",height=7,selectmode="browse")
        for col,label,w,minimum,stretch in (
                ("use","参与",52,45,False),("order","顺序",52,42,False),
                ("name","片段名称",225,100,True),("time","原视频时间范围",255,170,True),
                ("size","裁剪画面",125,100,True)):
            self.tree.heading(col,text=label)
            self.tree.column(col,width=w,minwidth=minimum,stretch=stretch)
        scrollbar=ttk.Scrollbar(list_box,orient="vertical",command=self.tree.yview)
        self.tree.configure(yscrollcommand=scrollbar.set)
        scrollbar.pack(side="right",fill="y")
        self.tree.pack(side="left",fill="both",expand=True)
        self.tree.bind("<ButtonRelease-1>",self.on_click)
        self.tree.bind("<space>",lambda e:(self.toggle_highlight(),"break")[1])

        ttk.Label(body,textvariable=self.summary,foreground=GREEN,wraplength=750).pack(anchor="w",pady=(6,2))
        ttk.Label(body,text="不同尺寸居中补黑边，不拉伸；各段保留原裁剪、文字、打码。",
                  foreground="#64748b",wraplength=750).pack(anchor="w",pady=(0,7))

        actions=ttk.Frame(body)
        actions.pack(fill="x",pady=(9,0))
        ttk.Button(actions,text="取消",command=self.destroy).pack(side="right")
        self.start_button=ttk.Button(actions,text="合并并进入编辑",style="Accent.TButton",command=self.confirm)
        self.start_button.pack(side="right",padx=8)
        ttk.Label(actions,text="先生成临时预览，确认编辑后才正式导出。",foreground="#64748b").pack(side="left")
        self.protocol("WM_DELETE_WINDOW",self.destroy)
        self.bind("<Escape>",lambda e:self.destroy())
        self.refresh(0)
        self.deiconify()
        self.update_idletasks()
        self.lift()
        try:self.grab_set()
        except tk.TclError:pass

    def selected_index(self):
        chosen=self.tree.selection()
        return int(chosen[0]) if chosen else None

    def refresh(self,index=None):
        for node in self.tree.get_children():self.tree.delete(node)
        order=0
        for i,(task,included) in enumerate(self.rows):
            if included:order+=1
            size="全画面" if task.crop is None else f"{task.crop[2]}×{task.crop[3]}"
            if task.effects:size+=f" · {len(task.effects)}效果"
            self.tree.insert("","end",iid=str(i),
                             values=("☑" if included else "☐",order if included else "—",task.name,
                                     f"{format_time(task.start)} – {format_time(task.end)}",size))
        if index is not None and 0<=index<len(self.rows):
            self.tree.selection_set(str(index))
            self.tree.see(str(index))
        self.update_summary()

    def chosen_tasks(self):
        return [task for task,included in self.rows if included]

    def update_summary(self):
        chosen=self.chosen_tasks()
        seconds=sum(task.end-task.start for task in chosen)
        summary=f"已选 {len(chosen)} 段 · 合计约 {format_time(seconds)}"
        if len(chosen)>=2:
            try:
                w,h=merge_canvas(self.info,chosen,"gif")
                summary+=f" · 合并画布 {w}×{h}"
            except ValueError as exc:summary+=f" · {exc}"
        self.summary.set(summary)
        if hasattr(self,"start_button"):
            self.start_button.configure(state="normal" if len(chosen)>=2 else "disabled")

    def select_all(self,value):
        index=self.selected_index()
        self.rows=[(task,value) for task,_ in self.rows]
        self.refresh(index)

    def on_click(self,event):
        if self.tree.identify_column(event.x)=="#1":
            row=self.tree.identify_row(event.y)
            if row:self.toggle(int(row))

    def toggle(self,index):
        if not 0<=index<len(self.rows):return
        task,included=self.rows[index]
        self.rows[index]=(task,not included)
        self.refresh(index)

    def toggle_highlight(self):
        index=self.selected_index()
        if index is not None:self.toggle(index)

    def move(self,delta):
        index=self.selected_index()
        if index is None:return
        new=index+delta
        if not 0<=new<len(self.rows):return
        self.rows[index],self.rows[new]=self.rows[new],self.rows[index]
        self.refresh(new)

    def sort_time(self):
        self.rows.sort(key=lambda item:(item[0].start,item[0].end))
        self.refresh(0)

    def confirm(self):
        tasks=self.chosen_tasks()
        try:
            merge_canvas(self.info,tasks,"gif")
        except ValueError as exc:
            messagebox.showwarning("合并选择",str(exc),parent=self)
            return
        self.result=tasks
        self.destroy()


class MergedOutputDialog(tk.Toplevel):
    """成片的画面编辑完成后才展示导出参数，返回编辑时保留裁剪和效果。"""

    def __init__(self,app,original_info,draft_info,task,previous=None,operation="合并"):
        super().__init__(app.root)
        self.withdraw()
        self.transient(app.root)
        self.app=app
        self.original_info=original_info
        self.draft_info=draft_info
        self.task=task
        self.operation=operation
        self.result=None
        self.title(f"{operation}成片 · 导出设置")
        self.configure(bg=BG)
        self.fmt=tk.StringVar(master=self,value=previous.ext if previous else ("mp4" if operation=="剪辑" else app.video_format.get()))
        self.name=tk.StringVar(master=self,value=previous.target.stem if previous else task.name)
        self.directory=tk.StringVar(master=self,value=str(previous.target.parent) if previous else
                                    app.outdir_var.get() or str(original_info.path.parent/"output"))
        self.audio=tk.BooleanVar(master=self,value=previous.keep_audio if previous else False)
        self.overwrite=tk.BooleanVar(master=self,value=previous.overwrite if previous else False)
        self.fps=tk.StringVar(master=self,value=str(previous.fps or "") if previous else app.fps_var.get())
        self.width=tk.StringVar(master=self,value=str(previous.width or "") if previous else app.width_var.get())
        self.crf=tk.StringVar(master=self,value=str(previous.crf) if previous else app.crf_var.get())
        body=ttk.Frame(self,padding=15)
        body.pack(fill="both",expand=True)
        ttk.Label(body,text=f"导出{operation}后的完整视频",style="Heading.TLabel").pack(anchor="w")
        w,h=(draft_info.width,draft_info.height) if task.crop is None else task.crop[2:4]
        ttk.Label(body,text=f"时长约 {format_time(task.end-task.start)}  ·  裁剪尺寸 {w} × {h}  ·  整体效果 {len(task.effects)} 项",
                  foreground="#64748b").pack(anchor="w",pady=(3,10))
        form=ttk.Labelframe(body,text="输出设置",padding=10)
        form.pack(fill="x")
        form.columnconfigure(1,weight=1)
        ttk.Label(form,text="文件名").grid(row=0,column=0,sticky="w",padx=(0,8),pady=4)
        ttk.Entry(form,textvariable=self.name,width=40).grid(row=0,column=1,sticky="ew",pady=4)
        self.format_box=ttk.Combobox(form,textvariable=self.fmt,values=("mp4","gif"),state="readonly",width=8)
        self.format_box.grid(row=0,column=2,padx=(6,0),pady=4)
        self.format_box.bind("<<ComboboxSelected>>",lambda e:self.sync_format())
        ttk.Label(form,text="输出目录").grid(row=1,column=0,sticky="w",padx=(0,8),pady=4)
        ttk.Entry(form,textvariable=self.directory).grid(row=1,column=1,sticky="ew",pady=4)
        ttk.Button(form,text="选择…",command=self.browse).grid(row=1,column=2,padx=(6,0),pady=4)
        options=ttk.Frame(form)
        options.grid(row=2,column=0,columnspan=3,sticky="ew",pady=(6,2))
        self.audio_check=ttk.Checkbutton(options,text="保留原声（默认关闭）",variable=self.audio)
        self.audio_check.pack(side="left")
        ttk.Checkbutton(options,text="覆盖同名输出",variable=self.overwrite).pack(side="left",padx=(12,0))
        quality=ttk.Frame(form)
        quality.grid(row=3,column=0,columnspan=3,sticky="ew",pady=(6,0))
        ttk.Label(quality,text="MP4 CRF").pack(side="left")
        self.crf_entry=ttk.Entry(quality,textvariable=self.crf,width=6)
        self.crf_entry.pack(side="left",padx=(4,10))
        ttk.Label(quality,text="GIF 帧率").pack(side="left")
        self.fps_entry=ttk.Entry(quality,textvariable=self.fps,width=6)
        self.fps_entry.pack(side="left",padx=(4,10))
        ttk.Label(quality,text="GIF 最大宽度").pack(side="left")
        self.width_entry=ttk.Entry(quality,textvariable=self.width,width=7)
        self.width_entry.pack(side="left",padx=4)
        ttk.Label(quality,text="留空=原始",foreground="#64748b").pack(side="left")
        ttk.Label(body,text="原视频不会被覆盖；确认后才生成正式文件。",foreground="#64748b").pack(anchor="w",pady=(8,0))
        buttons=ttk.Frame(body)
        buttons.pack(fill="x",pady=(10,0))
        ttk.Button(buttons,text="返回编辑",command=self.destroy).pack(side="right")
        ttk.Button(buttons,text="确认导出",style="Accent.TButton",command=self.confirm).pack(side="right",padx=8)
        self.protocol("WM_DELETE_WINDOW",self.destroy)
        self.bind("<Escape>",lambda e:self.destroy())
        self.sync_format()
        self.deiconify()
        self.update_idletasks()
        self.lift()
        try:self.grab_set()
        except tk.TclError:pass

    def sync_format(self):
        mp4=self.fmt.get()=="mp4"
        if not mp4:self.audio.set(False)
        self.audio_check.configure(state="normal" if mp4 and self.draft_info.audio_streams else "disabled")
        self.crf_entry.configure(state="normal" if mp4 else "disabled")
        self.fps_entry.configure(state="disabled" if mp4 else "normal")
        self.width_entry.configure(state="disabled" if mp4 else "normal")

    def browse(self):
        directory=filedialog.askdirectory(parent=self,title=f"选择{self.operation}成片输出目录")
        if directory:self.directory.set(directory)

    def confirm(self):
        ext=self.fmt.get()
        try:
            name=self.name.get().strip() or self.original_info.path.stem+"_"+self.operation
            filename=output_name(ClipTask(name,0,1),self.original_info,ext)
            directory=Path(self.directory.get().strip() or self.original_info.path.parent/"output").expanduser().resolve()
            settings=MergedOutput(directory/filename,ext,
                fps=int(self.fps.get()) if ext=="gif" and self.fps.get().strip() else None,
                width=int(self.width.get()) if ext=="gif" and self.width.get().strip() else None,
                crf=int(self.crf.get()) if ext=="mp4" else 18,
                keep_audio=ext=="mp4" and self.audio.get(),overwrite=self.overwrite.get())
            validate_merged_output(self.original_info,self.draft_info,self.task,settings)
        except (ValueError,OSError) as exc:
            messagebox.showwarning(f"{self.operation}导出设置",str(exc),parent=self)
            return
        if settings.target.exists() and settings.overwrite:
            if not messagebox.askyesno("覆盖输出",f"确定覆盖现有文件？\n{settings.target}",parent=self):return
        self.result=settings
        self.destroy()


def cleanup_merge_workspace(workspace,preview_workers=()):
    """关闭编辑窗口后等待未结束的图片解码线程，再清理草稿（兼容 Windows 文件占用）。"""
    for worker in preview_workers:
        if worker is not None and worker.is_alive():worker.join(timeout=50)
    try:
        # 音频/视频播放进程停止后偶尔需要一点时间释放文件句柄。
        for _ in range(4):
            workspace.cleanup()
            path=Path(workspace.name)
            if not path.exists():return
            try:shutil.rmtree(path)
            except OSError:time.sleep(.2)
            else:return
        append_log(f"临时合并目录暂未能清理：{workspace.name}")
    except OSError as exc:
        append_log(f"临时合并目录清理失败：{exc}")


# ======================== 第一步 + 任务列表 + 导出主窗口 ========================

class VideoClipApp:
    def __init__(self,root):
        self.root=root
        self.info=None
        self.tasks=[]
        self.removal_ranges=[]
        self.events=queue.Queue()
        self.probing=False
        self.runner=None
        self.closing=False
        self.last_output=None
        self.marked_in=None
        self.marked_out=None
        self.fullscreen_window=None
        self.conversion_window=None
        self.merge_modal=None
        self.audio_var=tk.BooleanVar(master=root,value=True)
        root.title("视频片段工作台 · 全屏选段 / 画面编辑")
        root.configure(bg=BG)
        sw,sh=root.winfo_screenwidth(),root.winfo_screenheight()
        root.geometry(f"{max(900,min(1360,sw-50))}x{max(620,min(840,sh-100))}")
        root.minsize(min(900,sw-60),min(620,sh-100))
        self.setup_style()
        self.build_ui(sw,sh)
        self.preview.bind_playback_keys(root)
        root.protocol("WM_DELETE_WINDOW",self.close)
        root.bind("<F11>",lambda event:self.open_fullscreen())
        root.after(50,self.poll_events)

    def setup_style(self):
        style=ttk.Style(self.root)
        try: style.theme_use("clam")
        except tk.TclError: pass
        style.configure(".",font=FONT)
        style.configure("TFrame",background=BG)
        style.configure("TLabel",background=BG,foreground=NAVY)
        style.configure("Heading.TLabel",font=(FONT[0],16,"bold"),foreground=NAVY)
        style.configure("Subheading.TLabel",font=(FONT[0],11,"bold"),foreground=NAVY)
        style.configure("Accent.TButton",background=GREEN,foreground="#ffffff",padding=(10,6))
        style.map("Accent.TButton",background=[("active","#117d59"),("disabled","#91b6a8")],
                  foreground=[("disabled","#e5e7eb")])
        style.configure("TButton",padding=(7,4))
        style.configure("Player.TFrame",background="#131b25")
        style.configure("Player.TLabel",background="#131b25",foreground="#e4e9ef")
        style.configure("Player.TCheckbutton",background="#131b25",foreground="#e4e9ef")
        style.map("Player.TCheckbutton",background=[("active","#131b25")],foreground=[("disabled","#8290a0")])
        style.configure("Player.TButton",background="#283647",foreground="#f1f5f9",padding=(9,5))
        style.map("Player.TButton",background=[("active","#40536a"),("disabled","#283647")],
                  foreground=[("disabled","#8290a0")])
        style.configure("TLabelframe",background=BG)
        style.configure("TLabelframe.Label",background=BG,foreground=NAVY,font=(FONT[0],10,"bold"))
        style.configure("Treeview",rowheight=27,background="#ffffff",fieldbackground="#ffffff",
                        foreground=NAVY)
        style.configure("Treeview.Heading",font=(FONT[0],10,"bold"))

    def build_ui(self,sw,sh):
        top=ttk.Frame(self.root,padding=(16,12,16,7))
        top.pack(fill="x")
        title_row=ttk.Frame(top)
        title_row.pack(fill="x")
        ttk.Label(title_row,text="视频片段工作台",style="Heading.TLabel").pack(side="left")
        ttk.Button(title_row,text="格式转换 · 单文件 / 批量",style="Accent.TButton",
                   command=self.open_conversion).pack(side="right")
        ttk.Label(top,text="全屏选择时间范围或单帧，再裁剪画面、添加打码和文字，最后批量导出。",foreground="#64748b").pack(anchor="w",pady=(2,8))
        src_row=ttk.Frame(top)
        src_row.pack(fill="x")
        ttk.Label(src_row,text="视频文件",width=9).pack(side="left")
        self.path_var=tk.StringVar()
        path_entry=ttk.Entry(src_row,textvariable=self.path_var)
        path_entry.pack(side="left",fill="x",expand=True)
        path_entry.bind("<Return>",lambda e:self.open_video())
        ttk.Button(src_row,text="浏览…",command=self.browse_video).pack(side="left",padx=(7,0))
        self.open_button=ttk.Button(src_row,text="打开视频",command=self.open_video,style="Accent.TButton")
        self.open_button.pack(side="left",padx=(7,0))
        ff_row=ttk.Frame(top)
        ff_row.pack(fill="x",pady=(7,0))
        ttk.Label(ff_row,text="FFmpeg",width=9).pack(side="left")
        self.ffmpeg_var=tk.StringVar(value="ffmpeg")
        ttk.Entry(ff_row,textvariable=self.ffmpeg_var).pack(side="left",fill="x",expand=True)
        ttk.Button(ff_row,text="选择 exe…",command=self.browse_ffmpeg).pack(side="left",padx=(7,0))
        self.info_var=tk.StringVar(value="尚未打开视频")
        ttk.Label(top,textvariable=self.info_var,foreground="#64748b").pack(anchor="w",pady=(6,0))

        middle=ttk.Panedwindow(self.root,orient="horizontal")
        middle.pack(fill="both",expand=True,padx=16,pady=(4,10))
        left=ttk.Frame(middle,padding=(0,0,10,0))
        right=ttk.Frame(middle,padding=(10,0,0,0))
        middle.add(left,weight=3)
        middle.add(right,weight=2)
        viewer_header=ttk.Frame(left)
        viewer_header.pack(fill="x",pady=(0,5))
        ttk.Label(viewer_header,text="视频预览",style="Subheading.TLabel").pack(side="left")
        ttk.Button(viewer_header,text="全屏剪辑 / 截图  F11",style="Accent.TButton",command=self.open_fullscreen).pack(side="right")
        self.preview=VideoPreview(left,max_size=(max(390,min(810,int(sw*.60)-75)),
                                                  max(145,min(425,sh-480))),audio_var=self.audio_var)
        self.preview.pack(fill="x",pady=(0,6))
        self.preview.canvas.bind("<Double-Button-1>",lambda event:self.open_fullscreen())
        # 选段时间变量仍与全屏窗口共享，但主窗口不再重复展示选段表单。
        self.in_var=tk.StringVar(value="00:00:00.000")
        self.out_var=tk.StringVar(value="00:00:00.000")

        tasks_box=ttk.Labelframe(right,text="任务列表",padding=8)
        tasks_box.pack(fill="both",expand=True)
        columns=("name","time","crop")
        self.tree=ttk.Treeview(tasks_box,columns=columns,show="headings",height=6,selectmode="browse")
        self.tree.heading("name",text="文件名")
        self.tree.heading("time",text="时间范围")
        self.tree.heading("crop",text="裁剪尺寸")
        self.tree.column("name",width=150,minwidth=100,stretch=True)
        self.tree.column("time",width=175,minwidth=120,stretch=True)
        self.tree.column("crop",width=85,minwidth=70,stretch=False)
        scroll=ttk.Scrollbar(tasks_box,orient="vertical",command=self.tree.yview)
        self.tree.configure(yscrollcommand=scroll.set)
        scroll.pack(side="right",fill="y")
        self.tree.pack(fill="both",expand=True)
        self.tree.bind("<Double-1>",lambda e:self.edit_selected())
        actions=ttk.Frame(right)
        actions.pack(fill="x",pady=(6,7))
        ttk.Button(actions,text="编辑选中",command=self.edit_selected).pack(side="left")
        ttk.Button(actions,text="删除",command=self.remove_selected).pack(side="left",padx=5)
        ttk.Button(actions,text="区域应用全部",command=self.apply_all).pack(side="right")

        export=ttk.Labelframe(right,text="导出片段 / 合并",padding=10)
        export.pack(fill="x")
        self.video_format=tk.StringVar(value="gif")
        self.keep_audio_var=tk.BooleanVar(value=False)
        self.image_format=tk.StringVar(value="jpg")
        self.fps_var=tk.StringVar(value="")
        self.width_var=tk.StringVar(value="")
        self.crf_var=tk.StringVar(value="18")
        self.overwrite=tk.BooleanVar(value=False)
        self.outdir_var=tk.StringVar()
        r=ttk.Frame(export)
        r.pack(fill="x")
        ttk.Label(r,text="视频").pack(side="left")
        ttk.Combobox(r,textvariable=self.video_format,values=("mp4","gif"),state="readonly",width=7).pack(side="left",padx=(5,16))
        ttk.Label(r,text="截图").pack(side="left")
        ttk.Combobox(r,textvariable=self.image_format,values=("jpg","png"),state="readonly",width=7).pack(side="left",padx=5)
        audio_row=ttk.Frame(export)
        audio_row.pack(fill="x",pady=(4,0))
        self.keep_audio_check=ttk.Checkbutton(audio_row,text="导出保留原声",variable=self.keep_audio_var,state="disabled")
        self.keep_audio_check.pack(side="left")
        ttk.Label(audio_row,text="默认静音；GIF 不支持音频",foreground="#64748b").pack(side="left",padx=(6,0))
        self.video_format.trace_add("write",lambda *_:self.sync_export_audio())

        r=ttk.Frame(export)
        r.pack(fill="x",pady=(7,0))
        ttk.Label(r,text="GIF 帧率").pack(side="left")
        ttk.Entry(r,textvariable=self.fps_var,width=6).pack(side="left",padx=(4,10))
        ttk.Label(r,text="宽度").pack(side="left")
        ttk.Entry(r,textvariable=self.width_var,width=7).pack(side="left",padx=4)
        ttk.Label(r,text="留空 = 原始",foreground="#64748b").pack(side="left")
        r=ttk.Frame(export)
        r.pack(fill="x",pady=(7,0))
        ttk.Label(r,text="MP4 CRF").pack(side="left")
        ttk.Entry(r,textvariable=self.crf_var,width=6).pack(side="left",padx=5)
        ttk.Checkbutton(r,text="覆盖同名文件",variable=self.overwrite).pack(side="right")
        r=ttk.Frame(export)
        r.pack(fill="x",pady=(7,0))
        ttk.Label(r,text="输出").pack(side="left",padx=(0,6))
        ttk.Entry(r,textvariable=self.outdir_var).pack(side="left",fill="x",expand=True)
        ttk.Button(r,text="…",width=3,command=self.browse_output).pack(side="left",padx=(4,0))
        r=ttk.Frame(export)
        r.pack(fill="x",pady=(9,0))
        self.export_button=ttk.Button(r,text="开始批量导出",style="Accent.TButton",command=self.begin_export)
        self.export_button.pack(side="left",fill="x",expand=True)
        self.merge_button=ttk.Button(r,text="合并并编辑…",command=self.begin_merge)
        self.merge_button.pack(side="left",padx=(5,0))
        self.cancel_button=ttk.Button(r,text="停止",command=self.cancel_export,state="disabled")
        self.cancel_button.pack(side="left",padx=5)
        ttk.Button(r,text="打开目录",command=self.open_output).pack(side="left")
        self.progress=ttk.Progressbar(export,mode="determinate",maximum=100)
        self.progress.pack(fill="x",pady=(8,0))
        self.progress_var=tk.StringVar(value="等待导出")
        ttk.Label(export,textvariable=self.progress_var,foreground="#64748b").pack(anchor="w",pady=(3,0))

        console=ttk.Frame(self.root,padding=(16,0,16,12))
        console.pack(fill="x")
        ttk.Label(console,text="运行日志",style="Subheading.TLabel").pack(anchor="w")
        self.log_widget=tk.Text(console,height=4,wrap="none",bg="#202e3c",fg="#dde7ed",
                               font=("Consolas" if os.name=="nt" else "TkFixedFont",9),
                               borderwidth=0,padx=8,pady=5,state="disabled")
        self.log_widget.pack(fill="x",pady=(5,0))
        self.log("已启动。选择视频文件即可开始。")

    def log(self,text):
        append_log(text)
        self.log_widget.configure(state="normal")
        self.log_widget.insert("end",text.rstrip()+"\n")
        lines=int(self.log_widget.index("end-1c").split(".")[0])
        if lines>400: self.log_widget.delete("1.0",f"{lines-300}.0")
        self.log_widget.see("end")
        self.log_widget.configure(state="disabled")
        if sys.stdout is not None:
            try: print(text,flush=True)
            except (UnicodeError,OSError): pass

    def busy_guard(self):
        if self.probing:
            messagebox.showinfo("正在读取","请等待当前视频读取完成。",parent=self.root)
            return False
        if self.runner is not None:
            messagebox.showinfo("正在导出","请等待导出结束，或点击停止。",parent=self.root)
            return False
        return True

    def require_video(self):
        if not self.busy_guard(): return False
        if self.info is None:
            messagebox.showinfo("打开视频","请先打开一个视频文件。",parent=self.root)
            return False
        return True

    def open_conversion(self,source=None):
        if not self.busy_guard() or self.fullscreen_window is not None:return
        if self.conversion_window is not None:
            self.conversion_window.lift()
            return
        self.preview.pause()
        window=ConversionWindow(self,source if source is not None else self.path_var.get())
        self.conversion_window=window
        try:
            self.root.wait_window(window)
        finally:
            self.conversion_window=None

    def browse_video(self):
        if not self.busy_guard(): return
        name=filedialog.askopenfilename(parent=self.root,title="选择视频",
             filetypes=[("视频文件","*.mp4 *.mov *.mkv *.avi *.webm *.m4v *.wmv *.flv *.ts"),("所有文件","*.*")])
        if name:
            self.path_var.set(name)
            self.open_video()

    def browse_ffmpeg(self):
        if not self.busy_guard(): return
        name=filedialog.askopenfilename(parent=self.root,title="选择 ffmpeg",
             filetypes=[("FFmpeg","ffmpeg.exe ffmpeg"),("所有文件","*.*")])
        if name: self.ffmpeg_var.set(name)

    def browse_output(self):
        if not self.busy_guard(): return
        name=filedialog.askdirectory(parent=self.root,initialdir=self.outdir_var.get() or None)
        if name: self.outdir_var.set(name)

    def open_video(self):
        if not self.busy_guard(): return
        path=self.path_var.get().strip().strip('"')
        if not path:
            messagebox.showinfo("请选择视频","请浏览或输入视频路径。",parent=self.root)
            return
        if (self.tasks or self.removal_ranges) and not messagebox.askyesno("更换视频","打开其他视频将清空当前任务和待剪区间，是否继续？",parent=self.root):
            return
        self.preview.pause()
        self.probing=True
        self.open_button.configure(state="disabled")
        self.info_var.set("正在读取视频信息……")
        ff=self.ffmpeg_var.get()
        self.log(f"读取视频：{path}")
        def worker():
            try: self.events.put(("opened",probe_video(path,ff)))
            except Exception as exc: self.events.put(("open_error",str(exc)))
        threading.Thread(target=worker,daemon=True).start()

    def set_mark(self,which,position,include_frame=False):
        """在主窗口和全屏窗口之间同步精确的时间标记。"""
        if not self.info: return
        value=min(self.info.duration,max(0,float(position)))
        if which=="out" and include_frame:
            value=min(self.info.duration,value+self.info.step)
        var=self.in_var if which=="in" else self.out_var
        formatted=format_time(value)
        if which=="in": self.marked_in=(formatted,value)
        else: self.marked_out=(formatted,value)
        var.set(formatted)

    def marked_range(self):
        start=(self.marked_in[1] if self.marked_in and self.in_var.get()==self.marked_in[0]
               else parse_time(self.in_var.get()))
        end=(self.marked_out[1] if self.marked_out and self.out_var.get()==self.marked_out[0]
             else parse_time(self.out_var.get()))
        if self.info and abs(end-self.info.duration)<.001: end=self.info.duration
        return start,end

    def mark_in(self):
        if self.require_video():
            self.preview.pause()
            self.set_mark("in",self.preview.position)

    def mark_out(self):
        if self.require_video():
            self.preview.pause()
            self.set_mark("out",self.preview.position,include_frame=True)

    def whole_range(self):
        if self.require_video():
            self.in_var.set(format_time(0))
            self.out_var.set(format_time(self.info.duration))
            self.marked_in=(self.in_var.get(),0.0)
            self.marked_out=(self.out_var.get(),self.info.duration)

    def stash_current_clip(self,parent=None):
        """将当前时间区间直接加入列表，不弹出画面编辑器；可继续选下一段。"""
        if not self.require_video():return None
        self.preview.pause()
        try:
            start,end=self.marked_range()
            base=auto_name(self.info,start,end)
            name=base
            names={task.name.casefold() for task in self.tasks}
            i=2
            while name.casefold() in names:
                name=f"{base}_{i}"
                i+=1
            task=ClipTask(name,start,end)
            validate_task(task,self.info)
        except ValueError as exc:
            messagebox.showwarning("时间范围",str(exc),parent=parent or self.root)
            return None
        self.tasks.append(task)
        self.refresh_tasks(len(self.tasks)-1)
        self.log(f"暂存片段：{format_time(start)} – {format_time(end)}")
        return task

    def new_clip(self):
        if not self.require_video(): return
        self.preview.pause()
        try:
            start,end=self.marked_range()
            task=ClipTask(auto_name(self.info,start,end),start,end)
            validate_task(task,self.info)
        except ValueError as exc:
            messagebox.showwarning("时间范围",str(exc),parent=self.root)
            return
        self.edit_task(task)

    def new_snapshot(self):
        if not self.require_video(): return
        self.preview.pause()
        if self.preview.loading or not self.preview.frame_valid:
            messagebox.showinfo("等待预览","请等待画面加载成功后再选择截图。",parent=self.root)
            return
        self.snapshot_at(self.preview.position)

    def snapshot_at(self,start):
        task=ClipTask(auto_name(self.info,start),start)
        try: validate_task(task,self.info)
        except ValueError as exc:
            messagebox.showwarning("截图时间",str(exc),parent=self.root)
            return
        self.edit_task(task)

    def open_fullscreen(self):
        if not self.require_video(): return
        if self.fullscreen_window is not None: return
        position=self.preview.position
        playing=self.preview.playback is not None
        self.preview.pause()
        while True:
            player=FullscreenPlayer(self,position,playing)
            self.fullscreen_window=player
            try:
                self.root.wait_window(player)
                position=player.final_position
                self.preview.seek(position,immediate=True)
                if player.action=="clip":
                    self.new_clip()
                elif player.action=="snapshot":
                    self.snapshot_at(position)
                elif player.action=="merge":
                    if self.begin_merge():break
                    # 合并设置取消后自动返回全屏继续选段。
                elif player.action=="delete":
                    if self.begin_removal():break
                else:
                    break
                # 编辑后回到全屏，继续选下一段；按 Esc/F11 返回任务列表。
                playing=False
            finally:
                self.fullscreen_window=None

    def edit_task(self,task,index=None):
        self.preview.pause()
        editor=CropEditor(self.root,self.info,task,new_task=index is None,audio_var=self.audio_var)
        self.root.wait_window(editor)
        if editor.result is None: return
        if index is None:
            self.tasks.append(editor.result)
            index=len(self.tasks)-1
        else: self.tasks[index]=editor.result
        self.refresh_tasks(index)

    def selected_index(self):
        chosen=self.tree.selection()
        if not chosen:
            messagebox.showinfo("选择任务","请先在任务列表中选择一项。",parent=self.root)
            return None
        return int(chosen[0])

    def edit_selected(self):
        if not self.require_video(): return
        index=self.selected_index()
        if index is not None: self.edit_task(self.tasks[index],index)

    def remove_selected(self):
        if not self.require_video(): return
        index=self.selected_index()
        if index is not None:
            del self.tasks[index]
            self.refresh_tasks(min(index,len(self.tasks)-1))

    def apply_all(self):
        if not self.require_video(): return
        index=self.selected_index()
        if index is None: return
        crop=self.tasks[index].crop
        if not messagebox.askyesno("统一画面裁剪","将选中任务的裁剪区域应用到所有任务（包括截图）？",parent=self.root):
            return
        for task in self.tasks: task.crop=crop
        self.refresh_tasks(index)

    def refresh_tasks(self,index=None):
        for node in self.tree.get_children(): self.tree.delete(node)
        for i,task in enumerate(self.tasks):
            span=format_time(task.start) if task.end is None else f"{format_time(task.start)} – {format_time(task.end)}"
            crop=("全画面" if task.crop is None else f"{task.crop[2]}×{task.crop[3]}") + (f" · {len(task.effects)}项" if task.effects else "")
            self.tree.insert("","end",iid=str(i),values=(task.name,span,crop))
        if index is not None and 0<=index<len(self.tasks):
            self.tree.selection_set(str(index))
            self.tree.see(str(index))

    def sync_export_audio(self):
        available=self.video_format.get()=="mp4"
        if not available:self.keep_audio_var.set(False)
        self.keep_audio_check.configure(state="normal" if available and self.runner is None else "disabled")

    def begin_export(self):
        if not self.require_video(): return
        self.preview.pause()
        keep_audio=self.video_format.get()=="mp4" and self.keep_audio_var.get()
        try:
            fps=int(self.fps_var.get()) if self.fps_var.get().strip() else None
            width=int(self.width_var.get()) if self.width_var.get().strip() else None
            crf=int(self.crf_var.get())
            if fps is not None and not 1<=fps<=100: raise ValueError("GIF 帧率须为 1~100 或留空。")
            if width is not None and width<=0: raise ValueError("GIF 宽度须为正整数或留空。")
            if not 0<=crf<=51: raise ValueError("MP4 CRF 须为 0~51。")
            output=Path(self.outdir_var.get().strip() or self.info.path.parent/"output").expanduser().resolve()
            # 固定本次任务快照，导出过程中不依赖界面里的可变状态。
            tasks=[ClipTask(t.name,t.start,t.end,t.crop,[replace(e) for e in t.effects]) for t in self.tasks]
            overwrite=self.overwrite.get()
            plan=output_plan(self.info,tasks,output,self.video_format.get(),
                             self.image_format.get(),overwrite)
        except (ValueError,OSError) as exc:
            messagebox.showwarning("导出配置",str(exc),parent=self.root)
            return
        info=self.info
        self.last_output=output
        self.runner=ExportRunner(lambda line:self.events.put(("log",line)))
        runner=self.runner
        self.progress.configure(value=0,maximum=len(plan))
        self.progress_var.set(f"0/{len(plan)} 正在准备……")
        self.export_button.configure(state="disabled")
        self.merge_button.configure(state="disabled")
        self.cancel_button.configure(state="normal")
        self.sync_export_audio()
        self.log(f"开始导出 {len(plan)} 项（{'保留原声' if keep_audio else '静音'}） -> {output}")
        def worker():
            try:
                files=export_batch(info,plan,runner,fps,width,crf,overwrite,
                    lambda i,n,p:self.events.put(("progress",(i,n,p.name))),keep_audio=keep_audio)
                self.events.put(("export_done",files))
            except ExportCancelled as exc: self.events.put(("export_cancelled",str(exc)))
            except Exception as exc: self.events.put(("export_error",str(exc)))
        threading.Thread(target=worker,daemon=True).start()

    def begin_merge(self):
        if not self.require_video():return False
        if sum(t.end is not None for t in self.tasks)<2:
            messagebox.showinfo("合并多个片段","请先暂存或添加至少两个视频片段（截图不参与合并）。",parent=self.root)
            return False
        self.preview.pause()
        dialog=MergeDialog(self)
        self.merge_modal=dialog
        try:self.root.wait_window(dialog)
        finally:self.merge_modal=None
        tasks=dialog.result
        if tasks is None:return False
        return self.begin_draft(tasks,operation="合并")

    def begin_removal(self):
        if not self.require_video():return False
        self.preview.pause()
        try:
            tasks=deletion_tasks(self.info,list(self.removal_ranges))
            deleted,_=split_delete_ranges(self.info.duration,self.removal_ranges)
        except ValueError as exc:
            messagebox.showwarning("剪掉区间",str(exc),parent=self.root)
            return False
        self.log(f"剪掉 {len(deleted)} 段，保留 {len(tasks)} 段，预计成片 {format_time(sum(t.end-t.start for t in tasks))}")
        return self.begin_draft(tasks,operation="剪辑")

    def begin_draft(self,tasks,operation="合并"):
        info=self.info
        # 优先用输出所在磁盘放草稿；若该路径还不存在，使用已有的源文件目录。
        preferred=Path(self.outdir_var.get().strip() or info.path.parent/"output").expanduser().resolve()
        temp_parent=preferred if preferred.is_dir() else info.path.parent
        self.runner=ExportRunner(lambda line:self.events.put(("log",line)))
        runner=self.runner
        total=len(tasks)+1
        self.progress.configure(value=0,maximum=total)
        self.progress_var.set(f"0/{total} 正在准备{operation}预览……")
        self.export_button.configure(state="disabled")
        self.merge_button.configure(state="disabled")
        self.cancel_button.configure(state="normal")
        self.sync_export_audio()
        self.log(f"准备{operation}草稿：按顺序连接 {len(tasks)} 段，尚未正式导出。")
        def worker():
            workspace=None
            try:
                try:
                    workspace=tempfile.TemporaryDirectory(prefix=".clip_merge_edit_",dir=temp_parent,ignore_cleanup_errors=True)
                except OSError:
                    workspace=tempfile.TemporaryDirectory(prefix="clip_merge_edit_",ignore_cleanup_errors=True)
                draft_info=prepare_merged_edit(info,tasks,Path(workspace.name),runner,
                    lambda i,n,desc:self.events.put(("progress",(i,n,desc))),allow_single=operation=="剪辑")
                runner.check()
                # 由界面接管临时草稿的生命周期，直至确认导出或取消编辑。
                self.events.put(("merge_draft_ready",(workspace,info,draft_info,operation)))
                workspace=None
            except ExportCancelled as exc:
                self.events.put(("export_cancelled",str(exc)))
            except Exception as exc:
                self.events.put(("export_error",str(exc)))
            finally:
                if workspace is not None:cleanup_merge_workspace(workspace)
        threading.Thread(target=worker,daemon=True).start()
        return True

    def edit_merged_draft(self,workspace,original_info,draft_info,operation="合并"):
        """草稿准备好后弹出完整视频编辑器；只有最终确认才启动正式导出。"""
        preview_workers=[]
        task=ClipTask(original_info.path.stem+"_"+operation,0,draft_info.duration)
        self.runner=None
        self.cancel_button.configure(state="disabled")
        self.sync_export_audio()
        self.progress_var.set(f"{operation}草稿已准备，正在编辑完整视频")
        self.log(f"{operation}草稿：{draft_info.width}×{draft_info.height} · {format_time(draft_info.duration)}")
        handed_off=False
        first_edit=True
        try:
            while True:
                # 时间剪辑默认不应用上次画面裁剪，避免无意丢掉画面；预设仍可手动应用。
                editor=CropEditor(self.root,draft_info,task,new_task=False,audio_var=self.audio_var,merge_mode=True,
                                  restore_memory=first_edit and operation=="合并",operation=operation)
                first_edit=False
                preview_workers.append(editor.preview._worker)
                self.merge_modal=editor
                try:self.root.wait_window(editor)
                finally:self.merge_modal=None
                if editor.result is None:
                    self.progress_var.set(f"已取消{operation}编辑，原视频与区间标记保留")
                    self.log(f"已取消{operation}编辑，没有生成正式输出。")
                    return
                task=editor.result
                output_dialog=MergedOutputDialog(self,original_info,draft_info,task,operation=operation)
                self.merge_modal=output_dialog
                try:self.root.wait_window(output_dialog)
                finally:self.merge_modal=None
                settings=output_dialog.result
                if settings is not None:break
                # 返回编辑，而不是丢掉已调整好的裁剪框和文字/打码设置。
            self.last_output=settings.target.parent
            self.outdir_var.set(str(self.last_output))
            self.runner=ExportRunner(lambda line:self.events.put(("log",line)))
            runner=self.runner
            self.progress.configure(value=0,maximum=1)
            self.progress_var.set(f"正在导出编辑后的{operation}成片……")
            self.cancel_button.configure(state="normal")
            self.sync_export_audio()
            self.log(f"确认导出{operation}成片（{'保留原声' if settings.keep_audio else '静音'}）：{settings.target}")
            def worker():
                try:
                    output=export_edited_merge(original_info,draft_info,task,settings,runner)
                    self.events.put(("progress",(1,1,output.name)))
                    event=("export_done",[output])
                except ExportCancelled as exc:event=("export_cancelled",str(exc))
                except Exception as exc:event=("export_error",str(exc))
                finally:cleanup_merge_workspace(workspace,preview_workers)
                self.events.put(event)
            threading.Thread(target=worker,daemon=True).start()
            handed_off=True
        finally:
            if not handed_off:
                self.runner=None
                self.export_button.configure(state="normal")
                self.merge_button.configure(state="normal")
                self.cancel_button.configure(state="disabled")
                self.sync_export_audio()
                threading.Thread(target=cleanup_merge_workspace,args=(workspace,preview_workers),daemon=True).start()

    def cancel_export(self):
        if self.runner:
            self.runner.cancel()
            self.progress_var.set("正在取消……")
            self.cancel_button.configure(state="disabled")

    def open_output(self):
        folder=Path(self.outdir_var.get().strip() or (self.info.path.parent/"output" if self.info else "."))
        if not folder.is_dir():
            messagebox.showinfo("输出目录","输出目录还没有生成。",parent=self.root)
            return
        try:
            if os.name=="nt": os.startfile(str(folder.resolve()))
            elif sys.platform=="darwin": subprocess.Popen(["open",str(folder.resolve())])
            else: subprocess.Popen(["xdg-open",str(folder.resolve())])
        except OSError as exc:
            messagebox.showwarning("无法打开目录",str(exc),parent=self.root)

    def poll_events(self):
        for _ in range(100):
            try: kind,value=self.events.get_nowait()
            except queue.Empty: break
            if kind=="opened":
                self.probing=False
                self.open_button.configure(state="normal")
                self.info=value
                self.tasks.clear()
                self.removal_ranges.clear()
                self.refresh_tasks()
                self.path_var.set(str(value.path))
                self.outdir_var.set(str(value.path.parent/"output"))
                self.info_var.set(f"{value.width} × {value.height}   |   {value.fps:.3f} FPS   |   时长 {format_time(value.duration)}   |   音轨 {value.audio_streams} 条")
                self.preview.load(value)
                self.preview.canvas.focus_set()
                self.in_var.set(format_time(0))
                self.out_var.set(format_time(value.duration))
                self.marked_in=(self.in_var.get(),0.0)
                self.marked_out=(self.out_var.get(),value.duration)
                self.log(f"视频已打开：{value.width}x{value.height}，时长 {format_time(value.duration)}")
            elif kind=="open_error":
                self.probing=False
                self.open_button.configure(state="normal")
                self.info_var.set("读取失败")
                self.log("读取失败："+value)
                messagebox.showerror("打开视频失败",value,parent=self.root)
            elif kind=="log":
                self.log(value)
            elif kind=="progress":
                i,n,name=value
                self.progress.configure(value=i)
                self.progress_var.set(f"{i}/{n} 已完成：{name}")
            elif kind=="merge_draft_ready":
                workspace,original_info,draft_info,operation=value
                cancelled=self.runner is not None and self.runner.cancelled.is_set()
                self.runner=None
                if self.closing:
                    cleanup_merge_workspace(workspace)
                    self.finish_close()
                    return
                if cancelled:
                    cleanup_merge_workspace(workspace)
                    self.export_button.configure(state="normal")
                    self.merge_button.configure(state="normal")
                    self.cancel_button.configure(state="disabled")
                    self.sync_export_audio()
                    self.progress_var.set(f"已取消{operation}预览")
                    continue
                try:self.edit_merged_draft(workspace,original_info,draft_info,operation=operation)
                except Exception as exc:
                    # edit_merged_draft 自己清理还未移交给导出线程的草稿。
                    self.log(f"{operation}编辑失败：{exc}")
                    self.progress_var.set(f"{operation}编辑失败")
                    messagebox.showerror(f"{operation}编辑失败",str(exc),parent=self.root)
            elif kind in ("export_done","export_cancelled","export_error"):
                self.runner=None
                self.export_button.configure(state="normal")
                self.merge_button.configure(state="normal")
                self.cancel_button.configure(state="disabled")
                self.sync_export_audio()
                if kind=="export_done":
                    msg=f"已成功导出 {len(value)} 个文件。"
                    self.progress_var.set(msg)
                else:
                    msg=value
                    self.progress_var.set("已取消" if kind=="export_cancelled" else "导出失败")
                self.log(msg)
                if self.closing:
                    self.finish_close()
                    return
                if kind=="export_error":
                    messagebox.showerror("导出失败",msg,parent=self.root)
                elif kind=="export_done":
                    messagebox.showinfo("导出完成",msg,parent=self.root)
        self.root.after(50,self.poll_events)

    def close(self):
        if self.merge_modal is not None:
            modal=self.merge_modal
            if isinstance(modal,CropEditor):modal.cancel()
            else:modal.destroy()
            return
        if self.conversion_window is not None:
            self.conversion_window.close()
            return
        if self.runner:
            if not messagebox.askyesno("正在导出","是否取消当前导出并退出？",parent=self.root):
                return
            self.closing=True
            self.cancel_export()
            return
        self.finish_close()

    def finish_close(self):
        self.preview.shutdown()
        self.root.destroy()


def main():
    try:
        LOG_FILE.write_text("视频片段工作台启动\n",encoding="utf-8")
    except OSError:
        pass
    try:
        root=tk.Tk()
    except tk.TclError as exc:
        append_log(f"无法初始化 Tkinter：{exc}")
        print(f"无法初始化 Tkinter：{exc}\n请在有桌面的本地 Python 环境运行。",file=sys.stderr,flush=True)
        return 1
    app=VideoClipApp(root)
    # 回调异常也显示，避免图形窗口操作失败时看不到具体信息。
    def on_error(exc_type,exc,tb):
        import traceback
        details="".join(traceback.format_exception(exc_type,exc,tb))
        app.log(details)
        messagebox.showerror("程序错误",str(exc),parent=root)
    root.report_callback_exception=on_error
    if len(sys.argv)>1:
        if sys.argv[1]=="--convert":
            path=sys.argv[2] if len(sys.argv)>2 else ""
            root.after(100,lambda:app.open_conversion(path))
        else:
            path=sys.argv[1]
            as_path=Path(path)
            if as_path.is_dir() or (as_path.suffix.casefold() in IMAGE_INPUT_EXTS and as_path.suffix.casefold()!=".gif"):
                root.after(100,lambda:app.open_conversion(path))
            else:
                app.path_var.set(path)
                root.after(100,app.open_video)
    root.mainloop()
    return 0


if __name__=="__main__":
    sys.exit(main())
