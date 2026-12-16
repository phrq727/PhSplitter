"""
PhSplitter — splits a track into stems (demucs) and lets you mix them.
UI is a PySide6 port of the "immersive" look of the player (custom painted widgets,
muted violet accent, soft glow, film grain).

Run:   python main.py
Build: see the PyInstaller command given together with this file.
"""
from __future__ import annotations

import os
import sys

# --- windowed exe (no console): stdout/stderr are None, many libs (tqdm, torch) crash on that
if sys.stdout is None:
    sys.stdout = open(os.devnull, "w")
if sys.stderr is None:
    sys.stderr = open(os.devnull, "w")


# --- single instance: runs BEFORE the heavy imports so a second launch exits fast.
#     Skipped in multiprocessing children (they must not show the message).
_SINGLE_MUTEX = None
if os.name == "nt" and __name__ == "__main__" and not any("--multiprocessing" in _a for _a in sys.argv):
    _already = False
    try:
        import ctypes
        _k32 = ctypes.WinDLL("kernel32", use_last_error=True)
        _k32.CreateMutexW.restype = ctypes.c_void_p
        _k32.CreateMutexW.argtypes = [ctypes.c_void_p, ctypes.c_int, ctypes.c_wchar_p]
        _SINGLE_MUTEX = _k32.CreateMutexW(None, 0, "Local\\PhSplitter.SingleInstance.v1")
        _already = ctypes.get_last_error() == 183          # ERROR_ALREADY_EXISTS
    except Exception:
        _already = False
    if _already:
        try:
            _u32 = ctypes.WinDLL("user32", use_last_error=True)
            _u32.FindWindowW.restype = ctypes.c_void_p
            _u32.FindWindowW.argtypes = [ctypes.c_wchar_p, ctypes.c_wchar_p]
            _u32.IsIconic.argtypes = [ctypes.c_void_p]
            _u32.ShowWindow.argtypes = [ctypes.c_void_p, ctypes.c_int]
            _u32.SetForegroundWindow.argtypes = [ctypes.c_void_p]
            _u32.MessageBoxW.argtypes = [ctypes.c_void_p, ctypes.c_wchar_p, ctypes.c_wchar_p, ctypes.c_uint]
            _hwnd = _u32.FindWindowW("Qt6QWindowIcon", "PhSplitter")
            if _hwnd:                                       # window is already up -> just bring it to front
                if _u32.IsIconic(_hwnd):
                    _u32.ShowWindow(_hwnd, 9)               # SW_RESTORE (only if minimized)
                _u32.SetForegroundWindow(_hwnd)
            else:                                           # first copy is still starting
                _u32.MessageBoxW(None,
                                 "PhSplitter уже запущен - окно ещё открывается, подождите немного.\n\n"
                                 "PhSplitter is already running (the window is still opening).",
                                 "PhSplitter", 0x40 | 0x10000)
        except Exception:
            pass
        os._exit(0)

import importlib.util
import json
import math
import random
import re
import shutil
import subprocess
import threading
import time
import traceback
import urllib.request
import urllib.error
import tempfile
from collections import deque
from pathlib import Path

import numpy as np
import soundfile as sf

try:
    import sounddevice as sd
except Exception:          # PortAudio missing
    sd = None

from PySide6.QtCore import (Qt, QTimer, QRectF, QPointF, QPoint, QEasingCurve, Signal, QObject, QMimeData, QUrl)
from PySide6.QtGui import (QPainter, QPixmap, QImage, QColor, QFont, QFontMetrics, QPainterPath,
                           QLinearGradient, QRadialGradient, QPen, QShortcut, QKeySequence, QIcon,
                           QPolygonF, QFontDatabase, QDrag)
from PySide6.QtWidgets import (QApplication, QWidget, QAbstractButton, QScrollArea, QLabel,
                               QStackedWidget, QVBoxLayout, QHBoxLayout, QMenu, QFileDialog, QSizePolicy,
                               QMessageBox, QColorDialog, QGraphicsDropShadowEffect, QSystemTrayIcon)

APP_NAME = "PhSplitter"
APP_VER = "1.4"
FONT = "Segoe UI"
DEFAULT_ACCENT = "#8469b8"
ACCENT_PRESETS = ["#8469b8", "#9a80c8", "#6f64b4", "#a2709f", "#6d86b8", "#5fa39a"]

BG_MAIN = QColor("#08070b")
BG_SIDE = QColor("#0a090e")
COL_TEXT = QColor("#e6e1f0")
COL_SUB = QColor("#90899e")
COL_DIM = QColor("#5c5669")
COL_MUTE = QColor("#e0566a")
COL_SOLO = QColor("#e0a03c")

# --- demucs must not pop up console windows (ffmpeg calls) when running as a windowed exe
if os.name == "nt":
    _popen_init = subprocess.Popen.__init__

    def _popen_no_window(self, *a, **kw):
        kw["creationflags"] = kw.get("creationflags", 0) | 0x08000000   # CREATE_NO_WINDOW
        _popen_init(self, *a, **kw)

    subprocess.Popen.__init__ = _popen_no_window


# =============================================================================
# paths / settings
# =============================================================================
def app_dir() -> Path:
    if getattr(sys, "frozen", False):
        return Path(sys.executable).resolve().parent
    return Path(__file__).resolve().parent


def resource_path(rel: str) -> Path:
    """assets: next to main.py, or inside the PyInstaller bundle."""
    base = getattr(sys, "_MEIPASS", None)
    cands = ([Path(base) / rel] if base else []) + [app_dir() / rel, Path(__file__).resolve().parent / rel]
    for c in cands:
        if c.exists():
            return c
    return cands[0]


def load_app_font():
    """assets/font.ttf becomes the application font (falls back to Segoe UI)."""
    global FONT
    p = resource_path("assets/font.ttf")
    if p.exists():
        fid = QFontDatabase.addApplicationFont(str(p))
        fams = QFontDatabase.applicationFontFamilies(fid) if fid >= 0 else []
        if fams:
            FONT = fams[0]


def ensure_ffmpeg_on_path():
    """ffmpeg.exe / ffprobe.exe may lie next to the exe, in assets or in the bundle."""
    dirs = [app_dir(), app_dir() / "assets", app_dir() / "ffmpeg", app_dir() / "bin"]
    if getattr(sys, "_MEIPASS", None):
        dirs += [Path(sys._MEIPASS), Path(sys._MEIPASS) / "assets"]
    for d in dirs:
        if (d / "ffmpeg.exe").exists() or (d / "ffmpeg").exists():
            os.environ["PATH"] = str(d) + os.pathsep + os.environ.get("PATH", "")
            return


def cfg_path() -> Path:
    base = Path(os.environ.get("APPDATA") or (Path.home() / ".config"))
    d = base / APP_NAME
    try:
        d.mkdir(parents=True, exist_ok=True)
    except Exception:
        pass
    return d / "settings.json"


CFG_DEFAULTS = {"lang": "en", "accent": DEFAULT_ACCENT, "grain": True, "last_dir": "",
                "mode": "htdemucs_6s", "device": "auto", "out_dev": "", "master": 1.0,
                "out_mode": "track", "out_folder": "", "notify": True, "alt": False, "speed": {},
                "rl_strict": 0.5}


def load_cfg() -> dict:
    cfg = dict(CFG_DEFAULTS)
    try:
        cfg.update(json.loads(cfg_path().read_text("utf-8")))
    except Exception:
        pass
    return cfg


def save_cfg(cfg: dict):
    try:
        cfg_path().write_text(json.dumps(cfg, ensure_ascii=False, indent=2), "utf-8")
    except Exception:
        pass


# =============================================================================
# i18n
# =============================================================================
LANG = "en"
STR = {
    "en": {
        "nav_split": "Split", "nav_mixer": "Mixer", "nav_settings": "Settings",
        "tagline": "stem separator",
        "title_split": "Split a track into stems",
        "sub_split": "Extract vocals, drums, bass, guitar, piano and more from any audio file.\n"
                     "The stems are saved next to the original track.",
        "sub_split_folder": "Extract vocals, drums, bass, guitar, piano and more from any audio file.\n"
                            "The stems are saved in the chosen folder: {path}.",
        "drop_idle": "Drop an audio file here or click to browse",
        "drop_formats": "MP3 · WAV · FLAC · OGG · M4A · AAC",
        "drop_release": "Release to load the file",
        "drop_change": "Click to choose another file",
        "mode_label": "Mode",
        "stems_label": "Stems", "quality_label": "Quality",
        "stems_6": "6 stems", "stems_4": "4 stems", "stems_2": "Vocals / Instrumental",
        "stems_rl": "Rhythm/Lead Guitar",
        "stems_d_6": "Vocals, drums, bass, guitar, piano, other",
        "stems_d_4": "Vocals, drums, bass, other (guitar and keys stay inside \"other\")",
        "stems_d_2": "Vocals and instrumental (karaoke)",
        "stems_d_rl": "Vocals, rhythm guitar, lead guitar, other, bass, drums",
        "rl_hint": "Works best when the rhythm guitars are panned left / right and the lead sits in the centre.",
        "rl_reuse": "A finished 6-stem split was found - Rhythm/Lead will take only a few seconds.",
        "rl_mono_warn": "The guitar in this track is almost mono, so it cannot be split into rhythm and lead. "
                        "Everything went to the Lead stem.",
        "q_std": "Standard", "q_hq": "High", "q_max": "Maximum",
        "q_d_std": "Standard: one pass, fastest",
        "q_d_hq": "High: {s} shifts, overlap {o}{ft} — slow",
        "q_d_max": "Maximum: {s} shifts, overlap {o}{ft} — very slow",
        "q_ft": ", fine-tuned model",
        "mode_htdemucs_6s": "6 stems — vocals, drums, bass, guitar, piano, other",
        "mode_htdemucs": "4 stems — vocals, drums, bass, other (faster)",
        "mode_htdemucs_ft": "4 stems, fine-tuned — best quality, slower",
        "mode_vocals": "Vocals / Instrumental — karaoke",
        "mode_htdemucs_hq": "4 stems, high quality — 2 shifts (slow)",
        "mode_htdemucs_max": "4 stems, MAXIMUM — 5 shifts (very slow)",
        "est": "Estimated time: ~{t}",
        "est_rough": "Estimated time: ~{t} (rough — gets more accurate after the first run)",
        "bits24": " · 24-bit output",
        "warn_cpu": "No GPU is used — this will take a very long time.",
        "d_cfg": "{dev} · models {nb} · shifts {s} · overlap {o}{bits}",
        "d_model": "Model {i}/{n}", "d_shift": "Shift {i}/{n}", "d_part": "Pass {pct}%",
        "d_elapsed": "Elapsed {t}",
        "st_save_n": "Saving stem {i}/{n}: {name}…",
        "dev_gpu_short": "GPU", "dev_cpu_short": "CPU",
        "after_label": "When finished", "after_none": "Do nothing",
        "after_o_sleep": "Put the PC to sleep", "after_o_off": "Shut down the PC",
        "after_d_sleep": "The PC will go to sleep in {s} s.",
        "after_d_off": "The PC will shut down in {s} s.",
        "after_cancel": "Cancel",
        "log_path": "Processing log: {path}", "err_log": "\n\nLog: {path}",
        "btn_split": "Split track", "btn_open": "Open stems", "btn_resplit": "Split again",
        "out_folder": "Output folder: {path}",
        "cache_found": "Stems for this mode already exist — they open instantly.",
        "processing": "Processing: {name}",
        "stage_model": "Model", "stage_sep": "Separation", "stage_save": "Saving",
        "st_prepare": "Preparing the neural network…",
        "st_download": "Downloading model weights… {pct}%",
        "st_sep": "Separating instruments…",
        "st_save": "Saving stems…",
        "st_load": "Loading stems into the mixer…",
        "st_cancel": "Cancelling…",
        "eta": "About {t} left", "eta_calc": "Estimating time…",
        "btn_cancel": "Cancel",
        "hint_first": "On first launch the model (~80–300 MB) is downloaded automatically.",
        "err_title": "Error", "err_proc": "Processing failed",
        "err_nofile": "Select an existing audio file first.",
        "err_ffmpeg": "FFmpeg was not found. Install FFmpeg, or put ffmpeg.exe and ffprobe.exe "
                      "next to {app}.exe.",
        "err_demucs": "The demucs package is not available in this build.",
        "err_nowav": "No stems were produced.",
        "err_audio": "Audio output is unavailable (PortAudio / sound device).",
        "mixer_empty": "No stems loaded yet.\nSplit a track first.",
        "btn_goto_split": "Go to Split",
        "btn_folder": "Open folder",
        "tip_play": "Play / Pause (Space)", "tip_stop": "Stop",
        "master": "Master",
        "set_title": "Settings",
        "set_updates": "Updates", "btn_check_updates": "Check for updates",
        "update_checking": "Checking for updates…", "update_current": "You are using the latest version ({version}).",
        "update_available": "Version {version} is available (installed: {current}).",
        "update_check_error": "Could not check for updates:\n{error}",
        "update_not_exe": "Update checks are available in the packaged Windows app.",
        "set_ui": "Interface", "set_lang": "Language", "set_accent": "Accent colour",
        "set_grain": "Film texture",
        "set_audio": "Audio", "set_out": "Output device", "out_default": "System default",
        "set_proc": "Processing", "set_dev": "Device for separation",
        "set_rl": "Lead strictness (Rhythm/Lead)",
        "set_rl_d": "Lower: more goes to Lead (more rhythm may leak in).  Higher: only clearly detected lead goes to Lead.  "
                    "Press \"Split again\" to re-apply it in seconds.",
        "dev_auto": "Auto (GPU if available)", "dev_cpu": "CPU", "dev_cuda": "GPU (CUDA)",
        "gpu_check": "Checking for a GPU…",
        "gpu_found": "GPU detected: {name}",
        "gpu_none": "No CUDA GPU detected — the CPU will be used.",
        "set_keys": "Keyboard shortcuts",
        "k_space": "Play / Pause", "k_seek": "Seek −5 s / +5 s", "k_sel": "Select track",
        "k_ms": "Mute / Solo selected track", "k_home": "Jump to start",
        "k_open": "Open audio file", "k_start": "Start splitting", "k_cancel": "Cancel processing",
        "set_files": "Files", "set_save": "Save stems to", "save_track": "Next to the track",
        "save_custom": "Chosen folder", "btn_choose": "Choose folder…",
        "pick_folder": "Choose output folder",
        "set_notify": "Notify when finished", "notif_title": "Stems are ready",
        "notif_body": "{name} \u2014 {n} tracks",
        "pick_title": "Choose an audio file", "pick_audio": "Audio files", "pick_all": "All files",
        "pick_accent": "Accent colour",
        "stem_vocals": "Vocals", "stem_drums": "Drums", "stem_bass": "Bass", "stem_guitar": "Guitar",
        "stem_guitar_rhythm": "Rhythm guitar", "stem_guitar_lead": "Lead guitar",
        "stem_piano": "Key", "stem_other": "Other", "stem_no_vocals": "Instrumental",
    },
    "ru": {
        "nav_split": "Разделение", "nav_mixer": "Микшер", "nav_settings": "Настройки",
        "tagline": "разделение на стемы",
        "title_split": "Разделение трека на инструменты",
        "sub_split": "Выделите вокал, ударные, бас, гитару, клавишные и другое из любого аудиофайла.\n"
                     "Готовые дорожки сохранятся рядом с исходным треком.",
        "sub_split_folder": "Выделите вокал, ударные, бас, гитару, клавишные и другое из любого аудиофайла.\n"
                            "Готовые дорожки сохранятся в выбранную папку: {path}.",
        "drop_idle": "Перетащите аудиофайл сюда или нажмите для выбора",
        "drop_formats": "MP3 · WAV · FLAC · OGG · M4A · AAC",
        "drop_release": "Отпустите, чтобы загрузить файл",
        "drop_change": "Нажмите, чтобы выбрать другой файл",
        "mode_label": "Режим",
        "stems_label": "Дорожки", "quality_label": "Качество",
        "stems_6": "6 дорожек", "stems_4": "4 дорожки", "stems_2": "Вокал / Минус",
        "stems_rl": "Ритм/Лид гитара",
        "stems_d_6": "Вокал, ударные, бас, гитара, клавишные, прочее",
        "stems_d_4": "Вокал, ударные, бас, прочее (гитара и клавишные остаются в «прочем»)",
        "stems_d_2": "Вокал и минус (караоке)",
        "stems_d_rl": "Вокал, ритм-гитара, лид-гитара, прочее, бас, ударные",
        "rl_hint": "Лучше всего работает, когда ритм-гитары разведены влево / вправо, а лид стоит по центру.",
        "rl_reuse": "Найдено готовое разделение на 6 дорожек - Ритм/Лид займёт всего пару секунд.",
        "rl_mono_warn": "Гитара в этом треке почти моно, поэтому разделить её на ритм и лид нельзя. "
                        "Всё попало в дорожку «Лид-гитара».",
        "q_std": "Стандарт", "q_hq": "Высокое", "q_max": "Максимум",
        "q_d_std": "Стандарт: один проход, быстрее всего",
        "q_d_hq": "Высокое: сдвигов {s}, перекрытие {o}{ft} — долго",
        "q_d_max": "Максимум: сдвигов {s}, перекрытие {o}{ft} — очень долго",
        "q_ft": ", точная модель",
        "mode_htdemucs_6s": "6 дорожек — вокал, ударные, бас, гитара, клавишные, прочее",
        "mode_htdemucs": "4 дорожки — вокал, ударные, бас, прочее (быстрее)",
        "mode_htdemucs_ft": "4 дорожки, точная модель — лучшее качество, медленнее",
        "mode_vocals": "Вокал / Минус — караоке",
        "mode_htdemucs_hq": "4 дорожки, высокое качество — 2 прохода (долго)",
        "mode_htdemucs_max": "4 дорожки, МАКСИМУМ — 5 проходов (очень долго)",
        "est": "Оценка времени: ~{t}",
        "est_rough": "Оценка времени: ~{t} (примерно — уточнится после первой обработки)",
        "bits24": " · вывод в 24 бита",
        "warn_cpu": "Видеокарта не используется — обработка займёт очень много времени.",
        "d_cfg": "{dev} · моделей {nb} · сдвигов {s} · перекрытие {o}{bits}",
        "d_model": "Модель {i}/{n}", "d_shift": "Сдвиг {i}/{n}", "d_part": "Проход {pct}%",
        "d_elapsed": "Прошло {t}",
        "st_save_n": "Сохранение дорожки {i}/{n}: {name}…",
        "dev_gpu_short": "Видеокарта", "dev_cpu_short": "Процессор",
        "after_label": "По завершении", "after_none": "Ничего не делать",
        "after_o_sleep": "Перевести ПК в сон", "after_o_off": "Выключить ПК",
        "after_d_sleep": "Компьютер уйдёт в сон через {s} с.",
        "after_d_off": "Компьютер выключится через {s} с.",
        "after_cancel": "Отмена",
        "log_path": "Лог обработки: {path}", "err_log": "\n\nЛог: {path}",
        "btn_split": "Обработать трек", "btn_open": "Открыть дорожки", "btn_resplit": "Обработать заново",
        "out_folder": "Папка вывода: {path}",
        "cache_found": "Дорожки для этого режима уже есть — откроются мгновенно.",
        "processing": "Обработка: {name}",
        "stage_model": "Модель", "stage_sep": "Разделение", "stage_save": "Сохранение",
        "st_prepare": "Подготовка нейросети…",
        "st_download": "Загрузка весов модели… {pct}%",
        "st_sep": "Разделение инструментов…",
        "st_save": "Сохранение дорожек…",
        "st_load": "Загрузка дорожек в микшер…",
        "st_cancel": "Отмена…",
        "eta": "Осталось примерно {t}", "eta_calc": "Оценка времени…",
        "btn_cancel": "Отмена",
        "hint_first": "При первом запуске модель (~80–300 МБ) скачается автоматически.",
        "err_title": "Ошибка", "err_proc": "Ошибка обработки",
        "err_nofile": "Сначала выберите существующий аудиофайл.",
        "err_ffmpeg": "FFmpeg не найден. Установите FFmpeg или положите ffmpeg.exe и ffprobe.exe "
                      "рядом с {app}.exe.",
        "err_demucs": "Пакет demucs недоступен в этой сборке.",
        "err_nowav": "Дорожки не были созданы.",
        "err_audio": "Вывод звука недоступен (PortAudio / звуковое устройство).",
        "mixer_empty": "Дорожки ещё не загружены.\nСначала разделите трек.",
        "btn_goto_split": "Перейти к разделению",
        "btn_folder": "Открыть папку",
        "tip_play": "Пуск / Пауза (Пробел)", "tip_stop": "Стоп",
        "master": "Общая",
        "set_title": "Настройки",
        "set_updates": "Обновления", "btn_check_updates": "Проверить обновления",
        "update_checking": "Проверяем обновления…", "update_current": "Установлена последняя версия ({version}).",
        "update_available": "Доступна версия {version} (установлена: {current}).",
        "update_check_error": "Не удалось проверить обновления:\n{error}",
        "update_not_exe": "Проверка обновлений доступна в собранной версии приложения для Windows.",
        "set_ui": "Интерфейс", "set_lang": "Язык", "set_accent": "Цвет акцента",
        "set_grain": "Плёночная фактура",
        "set_audio": "Звук", "set_out": "Устройство вывода", "out_default": "По умолчанию в системе",
        "set_proc": "Обработка", "set_dev": "Устройство для разделения",
        "set_rl": "Строгость лида (Ритм/Лид)",
        "set_rl_d": "Меньше: больше звука уходит в лид (может проскакивать ритм).  Больше: в лид попадает только уверенно найденный лид.  "
                    "Нажми «Разделить заново», чтобы применить за пару секунд.",
        "dev_auto": "Авто (GPU, если есть)", "dev_cpu": "Процессор (CPU)", "dev_cuda": "Видеокарта (CUDA)",
        "gpu_check": "Проверка видеокарты…",
        "gpu_found": "Найдена видеокарта: {name}",
        "gpu_none": "Видеокарта CUDA не найдена — будет использован процессор.",
        "set_keys": "Горячие клавиши",
        "k_space": "Пуск / Пауза", "k_seek": "Перемотка −5 с / +5 с", "k_sel": "Выбор дорожки",
        "k_ms": "Mute / Solo выбранной дорожки", "k_home": "В начало",
        "k_open": "Открыть аудиофайл", "k_start": "Начать обработку", "k_cancel": "Отменить обработку",
        "set_files": "Файлы", "set_save": "Куда сохранять", "save_track": "Рядом с треком",
        "save_custom": "Выбранная папка", "btn_choose": "Выбрать папку…",
        "pick_folder": "Выберите папку для сохранения",
        "set_notify": "Уведомлять о завершении", "notif_title": "Дорожки готовы",
        "notif_body": "{name} \u2014 дорожек: {n}",
        "pick_title": "Выберите аудиофайл", "pick_audio": "Аудиофайлы", "pick_all": "Все файлы",
        "pick_accent": "Цвет акцента",
        "stem_vocals": "Вокал", "stem_drums": "Ударные", "stem_bass": "Бас", "stem_guitar": "Гитара",
        "stem_guitar_rhythm": "Ритм-гитара", "stem_guitar_lead": "Лид-гитара",
        "stem_piano": "Клавишные", "stem_other": "Прочее",
        "stem_no_vocals": "Минус (инструментал)",
    },
}


def tr(key, **kw):
    s = STR.get(LANG, {}).get(key) or STR["en"].get(key, key)
    return s.format(**kw) if kw else s


def set_lang(code):
    global LANG
    LANG = code if code in STR else "en"


class Tr:
    """Mixin: remembers (widget, key) pairs so texts can be refreshed on language change."""

    def _init_tr(self):
        self._tr = []

    def T(self, w, key):
        self._tr.append((w, key))
        w.setText(tr(key))
        return w

    def retr(self):
        for w, key in self._tr:
            try:
                w.setText(tr(key))
            except RuntimeError:
                pass


def fmt_time(sec):
    sec = max(0, int(sec))
    return f"{sec // 60:02d}:{sec % 60:02d}"


def fmt_eta(sec):
    m, s = divmod(max(1, int(sec)), 60)
    h, m = divmod(m, 60)
    if LANG == "ru":
        if h:
            return f"{h} ч {m} мин"
        return f"{m} мин {s} с" if m else f"{s} с"
    if h:
        return f"{h} h {m} min"
    return f"{m} min {s} s" if m else f"{s} s"


# =============================================================================
# modes / stems
# =============================================================================
# --- RL_SPLIT_PATCH: Rhythm/Lead Guitar -------------------------------------------------
RL_RAW = ["vocals", "drums", "bass", "guitar", "piano", "other"]          # what demucs really returns
RL_STEMS = ["vocals", "guitar_rhythm", "guitar_lead", "other", "bass", "drums"]
MODES = {
    "guitars_rl": dict(model="htdemucs_6s", suffix="_rl", two=None, rl="htdemucs_6s",
                       raw=RL_RAW, stems=RL_STEMS),
    "guitars_rl_hq": dict(model="htdemucs_6s", suffix="_rl_hq", two=None, shifts=2, overlap=0.5, hires=True,
                          rl="htdemucs_6s_hq", raw=RL_RAW, stems=RL_STEMS),
    "guitars_rl_max": dict(model="htdemucs_6s", suffix="_rl_max", two=None, shifts=5, overlap=0.6, hires=True,
                           rl="htdemucs_6s_max", raw=RL_RAW, stems=RL_STEMS),
    "htdemucs_6s": dict(model="htdemucs_6s", suffix="", two=None,
                        stems=["vocals", "drums", "bass", "guitar", "piano", "other"]),
    "htdemucs": dict(model="htdemucs", suffix="_4stems", two=None,
                     stems=["vocals", "drums", "bass", "other"]),
    "htdemucs_ft": dict(model="htdemucs_ft", suffix="_ft", two=None,
                        stems=["vocals", "drums", "bass", "other"]),
    # quality presets: fine-tuned bag of 4 models, N random shifts averaged, wide chunk overlap,
    # 24-bit output for lossless sources.  shifts / overlap are the two numbers to tweak.
    "htdemucs_hq": dict(model="htdemucs_ft", suffix="_hq", two=None, shifts=2, overlap=0.5, hires=True,
                        stems=["vocals", "drums", "bass", "other"]),
    "htdemucs_max": dict(model="htdemucs_ft", suffix="_max", two=None, shifts=5, overlap=0.6, hires=True,
                         stems=["vocals", "drums", "bass", "other"]),
    "vocals": dict(model="htdemucs", suffix="_karaoke", two="vocals",
                   stems=["vocals", "no_vocals"]),
    "vocals_hq": dict(model="htdemucs_ft", suffix="_karaoke_hq", two="vocals", shifts=2, overlap=0.5, hires=True,
                      stems=["vocals", "no_vocals"]),
    "vocals_max": dict(model="htdemucs_ft", suffix="_karaoke_max", two="vocals", shifts=5, overlap=0.6, hires=True,
                       stems=["vocals", "no_vocals"]),
    "htdemucs_6s_hq": dict(model="htdemucs_6s", suffix="_6s_hq", two=None, shifts=2, overlap=0.5, hires=True,
                           stems=["vocals", "drums", "bass", "guitar", "piano", "other"]),
    "htdemucs_6s_max": dict(model="htdemucs_6s", suffix="_6s_max", two=None, shifts=5, overlap=0.6, hires=True,
                            stems=["vocals", "drums", "bass", "guitar", "piano", "other"]),
}

# the two selectors on the Split page: (number of stems, quality) -> concrete mode above
MODE_MAP = {("6", "std"): "htdemucs_6s", ("6", "hq"): "htdemucs_6s_hq", ("6", "max"): "htdemucs_6s_max",
            ("4", "std"): "htdemucs", ("4", "hq"): "htdemucs_hq", ("4", "max"): "htdemucs_max",
            ("2", "std"): "vocals", ("2", "hq"): "vocals_hq", ("2", "max"): "vocals_max",
            ("rl", "std"): "guitars_rl", ("rl", "hq"): "guitars_rl_hq", ("rl", "max"): "guitars_rl_max"}
MODE_PARTS = {v: k for k, v in MODE_MAP.items()}


def norm_mode(key):
    """Old / unknown saved modes -> something the two selectors can show."""
    if key == "htdemucs_ft":            # the old single "fine-tuned" mode ~ today's 4 stems / High
        return "htdemucs_hq"
    return key if key in MODE_PARTS else "htdemucs_6s"
STEM_ORDER = ["vocals", "no_vocals", "guitar_rhythm", "guitar_lead", "guitar", "piano", "other", "bass", "drums"]
STEM_COLORS = {"vocals": "#b88cf0", "no_vocals": "#8fa8e0", "guitar": "#e07aa8", "piano": "#7f86e8",
               "guitar_rhythm": "#d9739f", "guitar_lead": "#f5a46b",
               "other": "#9a7be0", "bass": "#6a9be6", "drums": "#4fc3b3"}


AUDIO_EXTS = {".mp3", ".wav", ".flac", ".ogg", ".m4a", ".aac", ".wma", ".opus", ".aiff"}

OUT_ROOT = None        # Path of the chosen output folder, None = next to the track


def target_ext_for(path: Path) -> str:
    ext = path.suffix.lower()
    if ext == ".mp4":
        return ".mp3"
    return ext if ext in AUDIO_EXTS else ".mp3"


LOSSLESS_EXTS = {".wav", ".flac", ".aiff"}
DEFAULT_SPEED = {"cuda": 0.05, "cpu": 0.5}     # rough seconds of work per second of audio; refined after each run


def mode_params(mode: str) -> dict:
    m = MODES[mode]
    return dict(nb=int(m.get("nb", 4 if m["model"] == "htdemucs_ft" else 1)),
                shifts=max(1, int(m.get("shifts", 1))),
                overlap=float(m.get("overlap", 0.25)),
                hires=bool(m.get("hires", False)))


def wants_24bit(path, mode: str) -> bool:
    """Quality presets keep 24 bits, but only when the source itself is lossless (wav / flac / aiff)."""
    return mode_params(mode)["hires"] and Path(path).suffix.lower() in LOSSLESS_EXTS


def work_units(mode: str) -> float:
    p = mode_params(mode)
    return p["nb"] * p["shifts"] / (1.0 - p["overlap"])


def estimate_seconds(mode: str, dur: float, dev: str, speed: dict):
    """(seconds, calibrated). calibrated=False -> the built-in rough speed was used."""
    k = speed.get(dev)
    return dur * work_units(mode) * (k or DEFAULT_SPEED[dev]), bool(k)


def run_system_action(act: str):
    try:
        if act == "off":
            subprocess.Popen(["shutdown", "/s", "/t", "5"], creationflags=0x08000000)
        elif act == "sleep":
            subprocess.Popen(["rundll32.exe", "powrprof.dll,SetSuspendState", "0,1,0"], creationflags=0x08000000)
    except Exception:
        pass



def _convert_stem(src_wav: Path, dst_path: Path, hires: bool = False):
    ext = dst_path.suffix.lower()
    if ext == ".wav":
        shutil.move(str(src_wav), str(dst_path))
        return

    cmd = ["ffmpeg", "-y", "-hide_banner", "-loglevel", "error", "-i", str(src_wav)]
    if ext == ".mp3":
        cmd += ["-codec:a", "libmp3lame", "-b:a", "320k"]
    elif ext in (".m4a", ".aac"):
        cmd += ["-codec:a", "aac", "-b:a", "256k"]
    elif ext == ".ogg":
        cmd += ["-codec:a", "libvorbis", "-q:a", "7"]
    elif ext == ".opus":
        cmd += ["-codec:a", "libopus", "-b:a", "192k"]
    elif ext == ".flac":
        cmd += ["-codec:a", "flac"]
        if hires:
            cmd += ["-sample_fmt", "s32", "-bits_per_raw_sample", "24"]
    elif ext == ".aiff" and hires:
        cmd += ["-codec:a", "pcm_s24be"]
    cmd.append(str(dst_path))

    res = subprocess.run(cmd, capture_output=True, text=True)
    if res.returncode != 0:
        raise RuntimeError(res.stderr.strip() or f"ffmpeg failed converting to {ext}")


def out_root(path: Path) -> Path:
    return Path(OUT_ROOT) if OUT_ROOT else path.parent


def out_dir_for(path: Path, mode: str) -> Path:
    return out_root(path) / f"{path.stem}_stems{MODES[mode]['suffix']}"


def cached_stems(path: Path, mode: str):
    d = out_dir_for(path, mode)
    ext = target_ext_for(path)
    files = [d / f"{s}{ext}" for s in MODES[mode]["stems"]]
    if all(f.exists() for f in files):
        return files
    for fallback_ext in (".mp3", ".wav"):
        if fallback_ext != ext:
            fb_files = [d / f"{s}{fallback_ext}" for s in MODES[mode]["stems"]]
            if all(f.exists() for f in fb_files):
                return fb_files
    return None


# =============================================================================
# rhythm / lead guitar split  (RL_SPLIT_PATCH)
# =============================================================================
# Rhythm/Lead Guitar, v2 (RL_V2_PATCH)
# Why v2: v1 only asked "is this bin in the centre?" and dropped the lead wherever the rhythm was louder.
# v2 works in three steps:
#  1. spatial: lead = centre (mid) minus the rhythm that leaks into the centre (estimated from the side channel)
#  2. time: a lead is only taken where one is really playing (centre-coherent power + a peaky, melody-like
#     harmonic spectrum; the threshold is found per track)
#  3. pitch: where a melody pitch is found, the lead keeps only the harmonics of that pitch
# Lead + Rhythm still add up exactly to the original guitar stem.
RL_NFFT, RL_HOP = 4096, 1024
RL_STATS = {}                                   # diagnostics of the last split (written to the log)
TH_A, TH_B, HOLD = 0.55, 0.5, 6                 # lead-presence threshold (x track-adaptive value), hold in frames
RL_REUSE_EXTS = {".wav", ".flac", ".mp3", ".ogg", ".aiff"}


def _rl_sm(x):
    return x * x * (3.0 - 2.0 * x)


def _rl_bx(a, k):
    """moving average along the frequency axis of a [frames, bins] array."""
    nb = a.shape[1]
    c = np.concatenate([np.zeros((a.shape[0], 1), np.float64), np.cumsum(a, axis=1, dtype=np.float64)], axis=1)
    idx = np.arange(nb)
    hi = np.minimum(idx + k // 2 + 1, nb)
    lo = np.maximum(idx - k // 2, 0)
    return ((c[:, hi] - c[:, lo]) / (hi - lo)).astype(np.float32)


def _rl_bt(a, k):
    """moving average along the time axis (axis 0)."""
    acc = a.copy()
    cnt = np.ones((a.shape[0],) + (1,) * (a.ndim - 1), np.float32)
    for s in range(1, k // 2 + 1):
        acc[s:] += a[:-s]
        cnt[s:] += 1
        acc[:-s] += a[s:]
        cnt[:-s] += 1
    return acc / cnt


def _rl_otsu(v):
    """threshold splitting v into a low and a high group (0 when there is no real two-group structure)."""
    hist, edges = np.histogram(v, bins=64)
    p = hist / max(hist.sum(), 1)
    c = (edges[:-1] + edges[1:]) / 2
    w0 = np.cumsum(p)
    m0 = np.cumsum(p * c) / np.maximum(w0, 1e-12)
    mt = (p * c).sum()
    m1 = (mt - np.cumsum(p * c)) / np.maximum(1 - w0, 1e-12)
    var = w0 * (1 - w0) * (m0 - m1) ** 2
    i = int(np.argmax(var))
    if not (0.03 < w0[i] < 0.97) or m1[i] < 2.0 * max(m0[i], 1e-9):
        return 0.0
    return float(c[i])


def _rl_comb(f0, fk, hw_rel=0.035, hw_min=16.0):
    """[B, bins] harmonic comb (1 on the harmonics of f0, 0 between them)."""
    ratio = fk[None, :] / f0[:, None]
    hstar = np.maximum(np.round(ratio), 1.0)
    dist = np.abs(fk[None, :] - hstar * f0[:, None])
    sig = np.maximum(hw_min, hw_rel * fk)[None, :] / 1.6
    return np.exp(-0.5 * (dist / sig) ** 2).astype(np.float32)


def rl_split(g, strict=0.5, sr=44100):
    """g: float32 [n, 2] guitar stem.  Returns (rhythm [n,2], lead [n,2], L/R similarity of the whole stem).
    Lead = centre content after subtracting the rhythm that leaks into the centre, only where a lead is
    playing (activity gate) and, where a melody pitch is found, only on the harmonics of that pitch.
    Rhythm = guitar - lead, so the two always add up to the original."""
    strict = min(1.0, max(0.0, float(strict)))
    g = np.ascontiguousarray(g, dtype=np.float32)
    n = len(g)
    N, H = RL_NFFT, RL_HOP
    num = den = 0.0
    for c0 in range(0, n, 1 << 20):
        a_, b_ = g[c0:c0 + (1 << 20), 0].astype(np.float64), g[c0:c0 + (1 << 20), 1].astype(np.float64)
        num += float(np.dot(a_, b_))
        den += float(np.dot(a_, a_) + np.dot(b_, b_))
    sim_all = 2.0 * num / (den + 1e-12)
    RL_STATS.clear()
    if n < 2 * N:
        return g.copy(), np.zeros_like(g), sim_all

    win = np.sqrt(0.5 - 0.5 * np.cos(2.0 * np.pi * np.arange(N) / N)).astype(np.float32)
    xl = np.zeros(n + 2 * N + H, np.float32)
    xr = np.zeros(n + 2 * N + H, np.float32)
    xl[N:N + n] = g[:, 0]
    xr[N:N + n] = g[:, 1]
    vl = np.lib.stride_tricks.sliding_window_view(xl, N)[::H]
    vr = np.lib.stride_tricks.sliding_window_view(xr, N)[::H]
    nf, nb = len(vl), N // 2 + 1
    B = 128
    binhz = sr / N
    kmax = min(nb, int(10000.0 / binhz) + 1)             # analysis band: up to 10 kHz
    fk = np.arange(kmax, dtype=np.float32) * binhz

    def spec(b0, b1):
        return np.fft.rfft(vl[b0:b1] * win, axis=1), np.fft.rfft(vr[b0:b1] * win, axis=1)

    # ---- pass 1: power of mid and side (lightly smoothed in frequency, then in time)
    Pm = np.empty((nf, kmax), np.float32)
    Ps = np.empty((nf, kmax), np.float32)
    for b0 in range(0, nf, B):
        b1 = min(nf, b0 + B)
        L, R = spec(b0, b1)
        M, S = 0.5 * (L + R), 0.5 * (L - R)
        Pm[b0:b1] = _rl_bx((M.real ** 2 + M.imag ** 2)[:, :kmax].astype(np.float32), 5)
        Ps[b0:b1] = _rl_bx((S.real ** 2 + S.imag ** 2)[:, :kmax].astype(np.float32), 5)
    Pm = _rl_bt(Pm, 3)
    Ps = _rl_bt(Ps, 3)
    eps = 1e-9 + 1e-7 * float(Pm.mean())

    # ---- lead activity: how much centre-coherent power (mid - side) there is in the 150 Hz - 6 kHz band
    b_lo, b_hi = int(150 / binhz), min(kmax, int(6000 / binhz))
    ex = np.maximum(Pm[:, b_lo:b_hi] - Ps[:, b_lo:b_hi], 0.0).sum(1)
    rho = ex / (Pm[:, b_lo:b_hi].sum(1) + eps)
    rho = np.convolve(np.pad(rho, (2, 2), mode="edge"), np.ones(5) / 5.0, mode="valid")

    # ---- melody pitch: harmonic summation on the centre-coherent spectrum
    nc = int(np.log2(1400.0 / 180.0) * 48) + 1
    cand = 180.0 * 2.0 ** (np.arange(nc) / 48.0)
    hn = np.arange(1, 11)
    cb = np.round(cand[:, None] * hn[None, :] / binhz).astype(np.int64)
    wv = (hn ** -0.6)[None, :] * (cb < kmax - 1)
    cb = np.minimum(cb, kmax - 2)
    f0i = np.zeros(nf, np.int64)
    ratio = np.zeros(nf, np.float32)
    for b0 in range(0, nf, B):
        b1 = min(nf, b0 + B)
        A = np.sqrt(np.maximum(Pm[b0:b1] - Ps[b0:b1], 0.0))
        Am = np.maximum(np.maximum(A[:, :-2], A[:, 2:]), A[:, 1:-1])
        Am = np.concatenate([Am[:, :1], Am, Am[:, -1:]], axis=1)
        sal = (Am[:, cb] * wv[None]).sum(-1)
        f0i[b0:b1] = sal.argmax(1)
        ratio[b0:b1] = sal.max(1) / (sal.mean(1) + 1e-12)
    pad = np.pad(f0i, (2, 2), mode="edge")
    f0i = np.median(np.lib.stride_tricks.sliding_window_view(pad, 5), axis=1).astype(np.int64)
    ratio = np.convolve(np.pad(ratio, (1, 1), mode="edge"), np.ones(3) / 3.0, mode="valid")
    # presence of a lead = centre-coherent power AND a peaky harmonic (melody-like) spectrum; the threshold is
    # found per track (Otsu on the score) because a quiet lead and a loud lead need different thresholds
    score = rho * np.maximum(ratio - 2.0, 0.0)
    score = np.convolve(np.pad(score, (4, 4), mode="edge"), np.ones(9) / 9.0, mode="valid")
    th = _rl_otsu(score)
    th = max(th, 0.25) * (TH_A + TH_B * strict)
    gate = _rl_sm(np.clip((score - 0.8 * th) / (0.4 * th), 0.0, 1.0))
    # hold: keep the gate open a little around a lead note so that its attack and decay are not cut
    gate = np.lib.stride_tricks.sliding_window_view(np.pad(gate, (HOLD, HOLD)), 2 * HOLD + 1).max(1)
    gate = np.convolve(np.pad(gate, (2, 2), mode="edge"), np.ones(5) / 5.0, mode="valid").astype(np.float32)
    conf = _rl_sm(np.clip((ratio - 2.4) / 1.4, 0.0, 1.0)).astype(np.float32) * gate
    f0 = cand[f0i].astype(np.float32)

    # ---- pass 2: mask and overlap-add
    del rho, ratio, score
    gam = 0.9 + 0.8 * strict
    beta, lam = 0.85, 0.8
    lowcut = _rl_sm(np.clip((fk - 100.0) / 60.0, 0.0, 1.0))
    lead = np.zeros((len(xl), 2), np.float32)
    rhy = np.zeros((len(xl), 2), np.float32)
    act = 0.0
    for b0 in range(0, nf, B):
        b1 = min(nf, b0 + B)
        L, R = spec(b0, b1)
        pm, ps = Pm[b0:b1], Ps[b0:b1]
        G = np.clip(1.0 - gam * ps / (pm + eps), 0.0, 1.0) ** 1.3
        cf = conf[b0:b1, None]
        cmb = _rl_comb(f0[b0:b1], fk)
        mk = np.maximum(G * (1.0 - beta * cf * (1.0 - cmb)), lam * cf * cmb)
        mk = mk * gate[b0:b1, None] * lowcut[None, :]
        hi = mk[:, -60:].mean(1, keepdims=True) * 0.6
        mask = np.concatenate([mk, np.repeat(hi, nb - kmax, axis=1)], axis=1) if nb > kmax else mk
        ld = mask.astype(np.float32) * (0.5 * (L + R))
        ld_t = np.fft.irfft(ld, N, axis=1) * win
        rl_t = np.fft.irfft(L - ld, N, axis=1) * win
        rr_t = np.fft.irfft(R - ld, N, axis=1) * win
        for k in range(b1 - b0):
            s = (b0 + k) * H
            lead[s:s + N, 0] += ld_t[k]
            lead[s:s + N, 1] += ld_t[k]
            rhy[s:s + N, 0] += rl_t[k]
            rhy[s:s + N, 1] += rr_t[k]
    lead *= 0.5                                     # sqrt-hann^2 at 75 % overlap sums to 2
    rhy *= 0.5
    lead, rhy = lead[N:N + n], rhy[N:N + n]
    e_l = e_g = 0.0
    for c0 in range(0, n, 1 << 20):
        e_l += float((lead[c0:c0 + (1 << 20), 0].astype(np.float64) ** 2).sum())
        e_g += float((g[c0:c0 + (1 << 20)].astype(np.float64) ** 2).sum()) / 2
    RL_STATS.update(active=round(float((gate > 0.5).mean()), 3),
                    pitch=round(float((conf > 0.5).mean()), 3),
                    lead_share=round(e_l / (e_g + 1e-12), 3))
    return rhy, lead, sim_all


def rl_reuse_files(path, mode):
    """Rhythm/Lead modes: files of an already finished 6-stem split of the same quality (or None)."""
    src = MODES[mode].get("rl")
    if not src:
        return None
    files = cached_stems(path, src)
    if not files:
        return None
    ext = target_ext_for(path)
    if ext not in RL_REUSE_EXTS or any(f.suffix.lower() != ext for f in files):
        return None
    return files


# =============================================================================
# painting helpers
# =============================================================================
def lerp(a, b, t):
    return a + (b - a) * t


def lerp_color(c1, c2, t):
    return QColor(int(lerp(c1.red(), c2.red(), t)), int(lerp(c1.green(), c2.green(), t)),
                  int(lerp(c1.blue(), c2.blue(), t)), int(lerp(c1.alpha(), c2.alpha(), t)))


def with_alpha(c, a):
    x = QColor(c)
    x.setAlpha(int(max(0, min(255, a))))
    return x


def apply_soft_text(widget, color=QColor(174, 158, 214, 46), blur=6.0):
    eff = QGraphicsDropShadowEffect(widget)
    eff.setBlurRadius(blur)
    eff.setOffset(0.0, 0.0)
    eff.setColor(color)
    widget.setGraphicsEffect(eff)


def draw_glow_text(p, rect, flags, text, color, glow_col=None, spread=1.3, glow_alpha=32):
    if not text:
        return
    p.save()
    p.setRenderHint(QPainter.TextAntialiasing, True)
    base = QColor(color)
    if glow_alpha > 0 and spread > 0:
        p.setPen(with_alpha(glow_col if glow_col is not None else base, glow_alpha * 1.15))
        d = spread * 0.85
        for dx, dy in ((-d, -d), (d, -d), (-d, d), (d, d)):
            p.drawText(rect.translated(dx, dy), flags, text)
    p.setPen(with_alpha(base, int(base.alpha() * 0.96)))
    p.drawText(rect, flags, text)
    p.restore()


def paint_icon(p, name, rect, color, width=1.8):
    p.save()
    p.setRenderHint(QPainter.Antialiasing)
    x, y, w, h = rect.x(), rect.y(), rect.width(), rect.height()

    def P(u, v):
        return QPointF(x + u * w, y + v * h)

    pen = QPen(color, width)
    pen.setCapStyle(Qt.RoundCap)
    pen.setJoinStyle(Qt.RoundJoin)
    p.setPen(pen)
    p.setBrush(Qt.NoBrush)
    fill = QColor(color)

    def poly(points, close=False, filled=False):
        path = QPainterPath()
        path.moveTo(P(*points[0]))
        for pt in points[1:]:
            path.lineTo(P(*pt))
        if close:
            path.closeSubpath()
        if filled:
            p.setBrush(fill)
        p.drawPath(path)
        p.setBrush(Qt.NoBrush)

    if name == "play":
        poly([(.32, .20), (.32, .80), (.80, .50)], True, True)
    elif name == "pause":
        p.setBrush(fill)
        p.drawRoundedRect(QRectF(x + .27 * w, y + .22 * h, .17 * w, .56 * h), 1.2, 1.2)
        p.drawRoundedRect(QRectF(x + .56 * w, y + .22 * h, .17 * w, .56 * h), 1.2, 1.2)
    elif name == "stop":
        p.setBrush(fill)
        p.drawRoundedRect(QRectF(x + .26 * w, y + .26 * h, .48 * w, .48 * h), 2, 2)
    elif name == "plus":
        poly([(.5, .2), (.5, .8)])
        poly([(.2, .5), (.8, .5)])
    elif name == "folder":
        poly([(.12, .30), (.38, .30), (.46, .40), (.88, .40), (.88, .76), (.12, .76)], True)
    elif name == "gear":
        p.drawEllipse(P(.5, .5), .16 * w, .16 * h)
        for k in range(8):
            a = k * math.pi / 4
            poly([(.5 + .27 * math.cos(a), .5 + .27 * math.sin(a)), (.5 + .39 * math.cos(a), .5 + .39 * math.sin(a))])
        p.drawEllipse(P(.5, .5), .27 * w, .27 * h)
    elif name == "close":
        poly([(.28, .28), (.72, .72)])
        poly([(.72, .28), (.28, .72)])
    elif name == "check":
        poly([(.22, .52), (.42, .72), (.80, .30)])
    elif name == "note":
        p.setBrush(fill)
        p.drawEllipse(P(.36, .74), .15 * w, .11 * h)
        p.setBrush(Qt.NoBrush)
        poly([(.50, .72), (.50, .20)])
        path = QPainterPath()
        path.moveTo(P(.50, .20))
        path.cubicTo(P(.62, .32), P(.82, .32), P(.80, .54))
        p.drawPath(path)
    elif name == "upload":
        poly([(.5, .62), (.5, .16)])
        poly([(.30, .34), (.5, .14), (.70, .34)])
        poly([(.16, .60), (.16, .84), (.84, .84), (.84, .60)])
    elif name == "volume":
        poly([(.12, .40), (.28, .40), (.48, .22), (.48, .78), (.28, .60), (.12, .60)], True)
        p.drawArc(QRectF(x + .40 * w, y + .34 * h, .30 * w, .32 * h), -50 * 16, 100 * 16)
        p.drawArc(QRectF(x + .32 * w, y + .24 * h, .50 * w, .52 * h), -50 * 16, 100 * 16)
    elif name == "chevron":
        poly([(.30, .40), (.50, .60), (.70, .40)])
    elif name == "split":
        for i, hh in enumerate((.30, .70, .50, .85, .40)):
            xx = .14 + i * .18
            poly([(xx, .5 - hh / 2), (xx, .5 + hh / 2)])
    elif name == "mixer":
        for xx, ky in ((.25, .38), (.5, .62), (.75, .34)):
            poly([(xx, .18), (xx, .82)])
            p.setBrush(fill)
            p.drawEllipse(P(xx, ky), .09 * w, .09 * h)
            p.setBrush(Qt.NoBrush)
    p.restore()


def draw_glow_icon(p, name, rect, color, glow_col=None, spread=1.4, width=1.8):
    gc = with_alpha(glow_col if glow_col is not None else color, 42)
    for dx, dy in ((-spread, 0), (spread, 0), (0, -spread), (0, spread)):
        paint_icon(p, name, rect.translated(dx, dy), gc, width=width + 0.5)
    paint_icon(p, name, rect, color, width=width)


_GRAIN = None


def grain_pm():
    global _GRAIN
    if _GRAIN is None:
        s = 256
        rng = np.random.default_rng(7)
        a = np.zeros((s, s, 4), np.uint8)
        a[..., :3] = 215
        n = rng.random((s, s))
        a[..., 3] = np.where(n > 0.84, rng.integers(10, 37, (s, s)), 0).astype(np.uint8)
        img = QImage(a.data, s, s, s * 4, QImage.Format_RGBA8888).copy()
        _GRAIN = QPixmap.fromImage(img)
    return _GRAIN


def paint_grain(p, rect, opacity=0.5):
    p.save()
    p.setOpacity(opacity)
    p.drawTiledPixmap(rect.toAlignedRect(), grain_pm())
    p.restore()


_WORN = {}
_FRAY = {}


def worn_pm(w, h, rgb, seed=1, fade=0.0):
    """Uneven, eroded fill: the colour with thin spots and wear streaks (cached)."""
    w, h = max(2, int(w)), max(2, int(h))
    key = (w, h, rgb, seed, round(fade, 2))
    pm = _WORN.get(key)
    if pm is not None:
        return pm
    rng = np.random.default_rng(seed)
    cs = 4
    coarse = rng.random((h // cs + 2, w // cs + 2)).astype(np.float32)
    k = np.kron(coarse, np.ones((cs, cs), np.float32))[:h, :w]
    for s in (1, 2, 3):
        k = (k + np.roll(k, s, 0) + np.roll(k, -s, 0) + np.roll(k, s, 1) + np.roll(k, -s, 1)) / 5.0
    fine = rng.random((h, w)).astype(np.float32)
    a = 0.74 + 1.1 * (k - 0.5) + 0.40 * (fine - 0.5)
    for _ in range(max(1, h // 14)):                       # horizontal wear streaks
        a[int(rng.integers(0, h)), :] *= 0.7
    if fade > 0:
        a *= np.linspace(1.0, 1.0 - fade, w, dtype=np.float32)[None, :]
    a = np.clip(a, 0.16, 1.0)
    arr = np.empty((h, w, 4), np.uint8)
    arr[..., 0], arr[..., 1], arr[..., 2] = rgb
    arr[..., 3] = (a * 255).astype(np.uint8)
    pm = QPixmap.fromImage(QImage(arr.data, w, h, w * 4, QImage.Format_RGBA8888).copy())
    if len(_WORN) > 120:
        _WORN.clear()
    _WORN[key] = pm
    return pm


def paint_worn(p, rect, color, seed=1, opacity=1.0, fade=0.0):
    r = rect.toAlignedRect()
    pm = worn_pm(r.width(), r.height(), (color.red(), color.green(), color.blue()), seed, fade)
    p.save()
    p.setOpacity(p.opacity() * opacity * color.alphaF())
    p.drawPixmap(r, pm)
    p.restore()


def frayed_path(rect, seed=1, rough=0.9, step=8.0, cut=7.0):
    """Rectangle with slightly torn edges and cut corners."""
    key = (round(rect.left(), 1), round(rect.top(), 1), round(rect.width(), 1), round(rect.height(), 1),
           seed, rough, step, cut)
    path = _FRAY.get(key)
    if path is None:
        rng = random.Random(seed)
        l, t, r_, b = rect.left(), rect.top(), rect.right(), rect.bottom()
        pts = []

        def edge(x0, y0, x1, y1, nx, ny):
            n = max(1, int(math.hypot(x1 - x0, y1 - y0) / step))
            for i in range(n):
                f = i / n
                o = (rng.random() - 0.5) * 2.0 * rough
                pts.append(QPointF(x0 + (x1 - x0) * f + nx * o, y0 + (y1 - y0) * f + ny * o))

        edge(l + cut, t, r_ - cut, t, 0, 1)
        edge(r_, t + cut, r_, b - cut, -1, 0)
        edge(r_ - cut, b, l + cut, b, 0, -1)
        edge(l, b - cut, l, t + cut, 1, 0)
        path = QPainterPath()
        path.addPolygon(QPolygonF(pts))
        path.closeSubpath()
        if len(_FRAY) > 60:
            _FRAY.clear()
        _FRAY[key] = path
    return path


def make_film_overlay(w, h, dpr):
    """grain + micro scratches + dust + vignette, rendered once per window size."""
    pm = QPixmap(max(1, int(w * dpr)), max(1, int(h * dpr)))
    pm.setDevicePixelRatio(dpr)
    pm.fill(Qt.transparent)
    p = QPainter(pm)
    p.setRenderHint(QPainter.Antialiasing)
    paint_grain(p, QRectF(0, 0, w, h), 0.22)
    rng = random.Random(11)
    for _ in range(int(w * h / 32000) + 8):
        x, y = rng.uniform(0, w), rng.uniform(0, h)
        ang = rng.choice((math.pi / 2 + rng.uniform(-0.35, 0.35), rng.uniform(-0.25, 0.25),
                          math.pi / 2 + rng.uniform(-0.8, 0.8)))
        ln = rng.uniform(30, 260)
        p.setPen(QPen(QColor(220, 212, 236, rng.randint(6, 17)), rng.uniform(0.5, 0.9)))
        x2, y2 = x + math.cos(ang) * ln, y + math.sin(ang) * ln
        path = QPainterPath(QPointF(x, y))
        path.quadTo(QPointF((x + x2) / 2 + rng.uniform(-6, 6), (y + y2) / 2 + rng.uniform(-6, 6)), QPointF(x2, y2))
        p.drawPath(path)
    p.setPen(Qt.NoPen)
    for _ in range(int(w * h / 9000) + 20):
        p.setBrush(QColor(225, 218, 240, rng.randint(14, 40)))
        rr = rng.uniform(0.5, 1.3)
        p.drawEllipse(QPointF(rng.uniform(0, w), rng.uniform(0, h)), rr, rr)
    g = QRadialGradient(QPointF(w / 2, h / 2), math.hypot(w, h) / 2)
    g.setColorAt(0.0, QColor(0, 0, 0, 0))
    g.setColorAt(0.60, QColor(0, 0, 0, 0))
    g.setColorAt(1.0, QColor(0, 0, 0, 105))
    p.fillRect(QRectF(0, 0, w, h), g)
    p.end()
    return pm


# --- animation clock ---------------------------------------------------------------
class _Anim:
    def __init__(self, owner, key, start, end, ms, curve, on_value, on_done):
        self.owner, self.key = owner, key
        self.start, self.end = float(start), float(end)
        self.dur = max(0.001, ms / 1000.0)
        self.curve = QEasingCurve(curve)
        self.on_value, self.on_done = on_value, on_done
        self.t0 = time.perf_counter()
        self.dead = False

    def step(self, now):
        if self.dead:
            return False
        t = min(1.0, (now - self.t0) / self.dur)
        v = self.start + (self.end - self.start) * self.curve.valueForProgress(t)
        try:
            if self.on_value:
                self.on_value(v)
            if t >= 1.0:
                if self.on_done:
                    self.on_done()
                return False
        except RuntimeError:           # widget already deleted
            return False
        return True


_ANIMS: list = []
_TIMER = None


def _tick():
    global _ANIMS
    now = time.perf_counter()
    cur, _ANIMS = _ANIMS, []
    for a in cur:
        if a.step(now):
            _ANIMS.append(a)
    if not _ANIMS and _TIMER is not None:
        _TIMER.stop()


def animate(owner, key, start, end, ms, curve=QEasingCurve.OutCubic, on_value=None, on_done=None):
    global _TIMER
    for a in _ANIMS:
        if a.owner is owner and a.key == key:
            a.dead = True
    _ANIMS.append(_Anim(owner, key, start, end, ms, curve, on_value, on_done))
    if _TIMER is None:
        _TIMER = QTimer()
        _TIMER.setTimerType(Qt.PreciseTimer)
        _TIMER.timeout.connect(_tick)
    if not _TIMER.isActive():
        _TIMER.start(16)


class ElidedLabel(QLabel):
    """Single-line label that shortens its text with '…' instead of overflowing/clipping."""

    def __init__(self, text="", parent=None):
        super().__init__(parent)
        self._full = ""
        self.setSizePolicy(QSizePolicy.Ignored, QSizePolicy.Preferred)
        self.setMinimumWidth(10)
        self.setText(text)

    def setText(self, t):
        self._full = t
        self._elide()

    def resizeEvent(self, e):
        super().resizeEvent(e)
        self._elide()

    def _elide(self):
        QLabel.setText(self, QFontMetrics(self.font()).elidedText(self._full, Qt.ElideMiddle, max(10, self.width() - 4)))


def mk_label(text="", size=10, color=COL_TEXT, bold=False, wrap=False, mono=False, cls=QLabel):
    lab = cls(text)
    f = QFont(FONT, size)
    f.setBold(bold)
    lab.setFont(f)
    lab.setStyleSheet(f"color: rgba({color.red()},{color.green()},{color.blue()},{color.alpha()});"
                      "background: transparent;")
    lab.setWordWrap(wrap)
    return lab


# =============================================================================
# audio engine
# =============================================================================
_DEV_LOCK = threading.Lock()
_DEV_CACHE = {"t": 0.0, "v": None}


def list_output_devices(max_age: float = 15.0) -> list[str]:
    """Device enumeration is slow on Windows and settings.refresh() calls it many times,
    so the result is cached for `max_age` seconds (main() also warms it up in a thread)."""
    if sd is None:
        return []
    with _DEV_LOCK:
        if _DEV_CACHE["v"] is not None and time.monotonic() - _DEV_CACHE["t"] < max_age:
            return list(_DEV_CACHE["v"])
        names = []
        try:
            api = sd.query_devices(kind="output")["hostapi"]
            for d in sd.query_devices():
                if d["max_output_channels"] > 0 and d["hostapi"] == api and d["name"] not in names:
                    names.append(d["name"])
        except Exception:
            names = []
        _DEV_CACHE["t"], _DEV_CACHE["v"] = time.monotonic(), names
        return list(names)


def _resolve_device(name: str):
    if not name or sd is None:
        return None
    try:
        api = sd.query_devices(kind="output")["hostapi"]
        for i, d in enumerate(sd.query_devices()):
            if d["name"] == name and d["max_output_channels"] > 0 and d["hostapi"] == api:
                return i
    except Exception:
        pass
    return None


def soft_limit(x, th=0.9):
    a = np.abs(x)
    m = a > th
    if m.any():
        x[m] = np.sign(x[m]) * (th + (1.0 - th) * np.tanh((a[m] - th) / (1.0 - th)))
    return x


def _resample(data, sr_from, sr_to):
    if sr_from == sr_to:
        return data
    n = int(round(len(data) * sr_to / sr_from))
    xs = np.linspace(0, len(data) - 1, n)
    base = np.arange(len(data))
    return np.stack([np.interp(xs, base, data[:, c]) for c in range(data.shape[1])], 1).astype(np.float32)


class Engine:
    NPEAK = 1800

    def __init__(self):
        self.tracks: list[dict] = []
        self.levels: list[float] = []
        self.sr = 44100
        self.total = 0
        self.pos = 0
        self.playing = False
        self.master = 1.0
        self.device_name = ""
        self.stream = None
        self.lock = threading.Lock()

    # ---- loading
    def load_stems(self, files):
        self.stop()
        self.close_stream()
        loaded, max_len, sr0 = [], 0, None
        for path in files:
            path = Path(path)
            data, sr = sf.read(str(path), dtype="float32", always_2d=True)
            if data.shape[1] == 1:
                data = np.repeat(data, 2, axis=1)
            data = np.ascontiguousarray(data[:, :2])
            sr0 = sr0 or sr
            data = _resample(data, sr, sr0)
            max_len = max(max_len, len(data))
            key = path.stem.lower()
            loaded.append(dict(key=key, color=STEM_COLORS.get(key, "#9a7be0"), path=path, data=data,
                               volume=1.0, muted=False, solo=False, gain=1.0, peaks=None))
        for t in loaded:
            if len(t["data"]) < max_len:
                pad = np.zeros((max_len - len(t["data"]), 2), np.float32)
                t["data"] = np.vstack([t["data"], pad])
            t["peaks"] = self._peaks(t["data"])
        loaded.sort(key=lambda t: STEM_ORDER.index(t["key"]) if t["key"] in STEM_ORDER else 99)
        with self.lock:
            self.tracks = loaded
            self.levels = [0.0] * len(loaded)
            self.sr = sr0 or 44100
            self.total = max_len
            self.pos = 0

    def _peaks(self, data):
        mono = np.max(np.abs(data), axis=1)
        n = len(mono)
        bins = max(1, min(self.NPEAK, n))
        edges = np.linspace(0, n, bins + 1).astype(np.int64)[:-1]
        return np.maximum.reduceat(mono, edges).astype(np.float32)

    # ---- stream
    def _ensure_stream(self):
        if self.stream is not None:
            return
        if sd is None:
            raise RuntimeError(tr("err_audio"))
        try:
            self.stream = sd.OutputStream(samplerate=self.sr, channels=2, dtype="float32",
                                          device=_resolve_device(self.device_name),
                                          callback=self._callback, blocksize=2048)
            self.stream.start()
        except Exception as exc:
            self.stream = None
            raise RuntimeError(f"{tr('err_audio')}\n{exc}")

    def close_stream(self):
        if self.stream is not None:
            try:
                self.stream.stop()
                self.stream.close()
            except Exception:
                pass
            self.stream = None

    def set_device(self, name):
        self.device_name = name or ""
        if self.stream is not None:
            was = self.playing
            self.close_stream()
            if was:
                try:
                    self._ensure_stream()
                except RuntimeError:
                    self.playing = False

    def _callback(self, outdata, frames, t, status):
        with self.lock:
            tracks = self.tracks
            if not self.playing or not tracks:
                outdata.fill(0)
                for i in range(len(self.levels)):
                    self.levels[i] = 0.0
                return
            s = self.pos
            e = min(s + frames, self.total)
            n = e - s
            if n <= 0:
                self.playing = False
                outdata.fill(0)
                return
            mix = np.zeros((n, 2), np.float32)
            any_solo = any(x["solo"] for x in tracks)
            for i, tr_ in enumerate(tracks):
                audible = tr_["solo"] if any_solo else not tr_["muted"]
                target = tr_["volume"] if audible else 0.0
                g0 = tr_["gain"]
                if g0 == 0.0 and target == 0.0:
                    self.levels[i] = 0.0
                    continue
                chunk = tr_["data"][s:e]
                if abs(g0 - target) > 1e-4:                      # smooth change, no clicks
                    seg = chunk * np.linspace(g0, target, n, dtype=np.float32)[:, None]
                else:
                    seg = chunk * target
                tr_["gain"] = target
                mix += seg
                self.levels[i] = float(np.max(np.abs(seg)))
            mix *= self.master
            soft_limit(mix)
            outdata[:n] = mix
            if n < frames:
                outdata[n:].fill(0)
                self.playing = False
            self.pos = e

    # ---- transport
    def play(self):
        if not self.tracks:
            return
        self._ensure_stream()
        if self.pos >= self.total:
            self.pos = 0
        self.playing = True

    def pause(self):
        self.playing = False

    def stop(self):
        self.playing = False
        self.pos = 0

    def seek(self, ratio):
        with self.lock:
            self.pos = int(max(0.0, min(1.0, ratio)) * self.total)

    def seek_seconds(self, delta):
        with self.lock:
            self.pos = int(max(0, min(self.total, self.pos + delta * self.sr)))

    def get_progress(self):
        if self.sr <= 0:
            return 0.0, 0.0
        return self.pos / self.sr, self.total / self.sr


# =============================================================================
# separation worker (demucs runs INSIDE this process — important for the frozen exe)
# =============================================================================
class Cancelled(Exception):
    pass


class _Sink:
    """Replacement for sys.stdout/stderr: parses demucs/tqdm output and aborts on cancel."""
    encoding = "utf-8"
    errors = "replace"

    def __init__(self, feed, cancel):
        self._feed, self._cancel = feed, cancel

    def write(self, s):
        if self._cancel.is_set():
            raise Cancelled()
        if s:
            self._feed(s)
        return len(s) if s else 0

    def flush(self):
        pass

    def isatty(self):
        return False

    def writable(self):
        return True

    def fileno(self):
        raise OSError("no fileno")


PCT = re.compile(r"(\d{1,3})%\|")


def log_path() -> Path:
    return cfg_path().with_name(f"{APP_NAME}.log")


class RunLog:
    """Plain-text processing log next to settings.json (trimmed past ~400 KB). Never raises."""
    MAX = 400_000

    def __init__(self):
        self.p = log_path()
        self.t0 = time.time()
        try:
            if self.p.exists() and self.p.stat().st_size > self.MAX:
                self.p.write_text(self.p.read_text("utf-8", "replace")[-self.MAX // 2:], "utf-8")
        except Exception:
            pass
        self("=" * 60)

    def __call__(self, msg: str):
        try:
            with open(self.p, "a", encoding="utf-8") as f:
                f.write(f"{time.strftime('%Y-%m-%d %H:%M:%S')} [{time.time() - self.t0:8.1f}s] {msg}\n")
        except Exception:
            pass


class SplitWorker(QObject):
    progress = Signal(float, str, float, int)     # fraction 0..1, stage, eta seconds (-1 unknown), download pct
    info = Signal(dict)                           # detailed status for the progress card
    done = Signal(list)
    failed = Signal(str)
    cancelled = Signal()
    rl_strict = 0.5                  # Rhythm/Lead: how strictly the centre is treated as lead (set by the window)
    rl_mono = False                  # Rhythm/Lead: the guitar stem was (almost) mono

    def __init__(self, engine: Engine, path: Path, mode: str, device: str, force: bool):
        super().__init__()
        self.engine, self.path, self.mode, self.device, self.force = engine, path, mode, device, force
        self._cancel = threading.Event()
        self.thread = None
        self.speed = None            # (device, seconds per unit of work) measured on this run
        self.log = RunLog()

    def start(self):
        self.thread = threading.Thread(target=self._run, daemon=True)
        self.thread.start()

    def cancel(self):
        self._cancel.set()

    def _emit(self, frac, stage, eta=-1.0, pct=-1):
        self.progress.emit(float(frac), stage, float(eta), int(pct))

    def _run(self):
        out_dir = out_dir_for(self.path, self.mode)
        tmp = out_root(self.path) / f".tmp_{APP_NAME}_{self.path.stem}"
        try:
            files = None if self.force else cached_stems(self.path, self.mode)
            if files is None:
                tmp.parent.mkdir(parents=True, exist_ok=True)
                if tmp.exists():
                    shutil.rmtree(tmp, ignore_errors=True)
                reuse = rl_reuse_files(self.path, self.mode)
                direct = set()                           # stems that can simply be copied from the 6-stem split
                if reuse:
                    self.log("rhythm/lead: re-using the finished 6-stem split: " + str(reuse[0].parent))
                    self._emit(0.9, "sep")
                    found = {f.stem: f for f in reuse}
                    direct = {"vocals", "drums", "bass"}
                else:
                    self._emit(0.0, "model")
                    self._start_info()
                    self._demucs(tmp)
                    self._finish_sep()
                    self._emit(0.975, "save")
                    wanted = set(MODES[self.mode].get("raw", MODES[self.mode]["stems"]))
                    found = {
                        w.stem: w
                        for w in tmp.rglob("*")
                        if w.is_file() and w.stem in wanted and w.suffix.lower() in AUDIO_EXTS
                    }
                if not found:
                    raise RuntimeError(tr("err_nowav"))
                if MODES[self.mode].get("rl"):
                    self._emit(0.975, "save")
                    found = self._rl_stage(found, tmp)
                out_dir.mkdir(parents=True, exist_ok=True)
                ext = target_ext_for(self.path)
                files = []
                names = [n for n in MODES[self.mode]["stems"] if n in found]
                hires = wants_24bit(self.path, self.mode)
                for i, name in enumerate(names, 1):
                    self.info.emit(dict(kind="save", i=i, n=len(names), name=name))
                    self._emit(0.975 + 0.01 * (i - 1) / len(names), "save")
                    dest = out_dir / f"{name}{ext}"
                    if dest.exists():
                        dest.unlink()
                    if name in direct and found[name].suffix.lower() == ext.lower():
                        shutil.copy2(str(found[name]), str(dest))
                    else:
                        _convert_stem(found[name], dest, hires)
                    self.log(f"saved {dest.name} ({dest.stat().st_size / 1048576:.1f} MB)")
                    files.append(dest)
                shutil.rmtree(tmp, ignore_errors=True)
            self._emit(0.985, "load")
            self.engine.load_stems(files)
            self.log(f"done: {len(files)} stems")
            self.done.emit([str(f) for f in files])
        except Cancelled:
            shutil.rmtree(tmp, ignore_errors=True)
            self.log("cancelled by the user")
            self.cancelled.emit()
        except Exception as exc:
            shutil.rmtree(tmp, ignore_errors=True)
            if self._cancel.is_set():
                self.log("cancelled by the user")
                self.cancelled.emit()
            else:
                self.log("FAILED:\n" + traceback.format_exc())
                self.failed.emit((str(exc) or exc.__class__.__name__) + tr("err_log", path=log_path()))

    def _rl_stage(self, found, tmp):
        """Rhythm/Lead: split the guitar stem, fold piano into 'other'. Returns {stem name: file}."""
        work = tmp / "_rl"
        work.mkdir(parents=True, exist_ok=True)
        if "guitar" not in found:
            raise RuntimeError(tr("err_nowav"))

        def rd(p):
            d, sr = sf.read(str(p), dtype="float32", always_2d=True)
            if d.shape[1] == 1:
                d = np.repeat(d, 2, axis=1)
            return np.ascontiguousarray(d[:, :2]), sr

        g, sr = rd(found["guitar"])
        strict = float(self.rl_strict)
        self.log(f"rhythm/lead split: strictness={strict:.2f} sr={sr} length={len(g) / sr:.1f}s")
        t0 = time.time()
        rhy, lead, sim = rl_split(g, strict, sr)
        self.rl_mono = sim > 0.97
        self.log(f"rhythm/lead done in {time.time() - t0:.1f}s, guitar L/R similarity={sim:.3f} {dict(RL_STATS)}"
                 + ("  (almost mono!)" if self.rl_mono else ""))
        out = {k: v for k, v in found.items() if k in ("vocals", "drums", "bass")}
        for name, arr in (("guitar_rhythm", rhy), ("guitar_lead", lead)):
            p = work / f"{name}.wav"
            sf.write(str(p), arr, sr, subtype="FLOAT")
            out[name] = p
        parts = [rd(found[k]) for k in ("other", "piano") if k in found]
        if parts:
            n = max(len(d) for d, _ in parts)
            mix = np.zeros((n, 2), np.float32)
            for d, _ in parts:
                mix[:len(d)] += d
            p = work / "other.wav"
            sf.write(str(p), mix, parts[0][1], subtype="FLOAT")
            out["other"] = p
        return out

    def _real_device(self):
        if self.device in ("cpu", "cuda"):
            return self.device
        try:
            import torch
            return "cuda" if torch.cuda.is_available() else "cpu"
        except Exception:
            return "cpu"

    def _start_info(self):
        p = mode_params(self.mode)
        self.dev_kind = self._real_device()
        hires = wants_24bit(self.path, self.mode)
        try:
            self.dur = sf.info(str(self.path)).duration
        except Exception:
            self.dur = None
        self.info.emit(dict(kind="cfg", dev=self.dev_kind, nb=p["nb"], shifts=p["shifts"],
                            overlap=p["overlap"], bits24=hires))
        self.log(f"start: {self.path} | mode={self.mode} model={MODES[self.mode]['model']} "
                 f"models={p['nb']} shifts={p['shifts']} overlap={p['overlap']} device={self.dev_kind} "
                 f"(setting: {self.device}) 24bit={hires} duration={self.dur}")

    def _finish_sep(self):
        t0 = getattr(self, "sep_t0", None)
        if not t0:
            return
        el = time.time() - t0
        self.log(f"separation finished in {el:.1f} s")
        dur = getattr(self, "dur", None)
        if dur and dur > 20:                         # very short files say nothing about the speed
            self.speed = (self.dev_kind, el / (dur * work_units(self.mode)))

    def _demucs(self, tmp: Path):
        m = MODES[self.mode]
        p = mode_params(self.mode)
        args = ["-n", m["model"], "-o", str(tmp)]
        if m["two"]:
            args += ["--two-stems", m["two"]]
        if p["shifts"] != 1:
            args += ["--shifts", str(p["shifts"])]
        if p["overlap"] != 0.25:
            args += ["--overlap", str(p["overlap"])]
        if wants_24bit(self.path, self.mode):
            args.append("--int24")
        if self.device in ("cpu", "cuda"):
            args += ["-d", self.device]
        args.append(str(self.path))
        self.log("demucs args: " + " ".join(args))

        st = dict(phase="model", bag=0, nb=p["nb"], last=0, t0=None)
        tail = deque(maxlen=12)

        def feed(s):
            for ln in re.split(r"[\r\n]+", s):
                ln = ln.strip()
                if ln and "%|" not in ln:
                    tail.append(ln[-300:])
                    self.log("demucs: " + ln[-300:])
            mb = re.search(r"bag of (\d+) models", s)
            if mb:
                st["nb"] = max(1, int(mb.group(1)))
            if "Separating track" in s:
                st["phase"] = "sep"
                st["t0"] = self.sep_t0 = time.time()
                self.log("separation started")
                self._emit(0.05, "sep")
                return
            mp = PCT.search(s)
            if not mp:
                if "ownload" in s and st["phase"] == "model":
                    self._emit(0.01, "model", -1, 0)
                return
            v = max(0, min(100, int(mp.group(1))))
            if st["phase"] == "model":                       # weights download bar
                self._emit(0.05 * v / 100.0, "model", -1, v)
                return
            if v < st["last"]:                               # tqdm bar restarted = next pass (model x shift)
                st["bag"] += 1
                self.log(f"pass {st['bag'] + 1}/{st['nb'] * p['shifts']} started")
            st["last"] = v
            n_pass = max(1, st["nb"] * p["shifts"])
            idx = min(st["bag"], n_pass - 1)
            frac = (idx + v / 100.0) / n_pass
            overall = 0.05 + 0.92 * frac
            eta, el = -1.0, 0.0
            if st["t0"]:
                el = time.time() - st["t0"]
                if frac > 0.04:
                    eta = el * (1.0 - frac) / frac
            self._emit(overall, "sep", eta)
            self.info.emit(dict(kind="sep", model=idx // p["shifts"] + 1, nb=st["nb"],
                                shift=idx % p["shifts"] + 1, shifts=p["shifts"], part=v, elapsed=el))

        old = sys.stdout, sys.stderr
        sink = _Sink(feed, self._cancel)
        sys.stdout = sys.stderr = sink
        try:
            try:
                import torch
                torch.backends.cudnn.enabled = False
                import demucs.separate as ds
            except ImportError:
                raise RuntimeError(tr("err_demucs"))
            try:
                ds.main(args)

            except SystemExit as e:
                if e.code not in (0, None):
                    raise RuntimeError("\n".join(tail) or f"demucs exit code {e.code}")
        except Cancelled:
            raise
        except RuntimeError:
            raise
        except Exception as exc:
            text = "\n".join(tail) or str(exc)
            if "ffmpeg" in (text + str(exc)).lower() or isinstance(exc, FileNotFoundError):
                raise RuntimeError(tr("err_ffmpeg", app=APP_NAME) + "\n\n" + text)
            raise RuntimeError(f"{exc.__class__.__name__}: {exc}\n{text}")
        finally:
            sys.stdout, sys.stderr = old


class GpuProbe(QObject):
    result = Signal(str)

    def start(self):
        threading.Thread(target=self._run, daemon=True).start()

    def _run(self):
        name = ""
        try:
            if importlib.util.find_spec("torch") is not None:
                import torch
                if torch.cuda.is_available():
                    name = torch.cuda.get_device_name(0)
        except Exception:
            pass
        self.result.emit(name)


# =============================================================================
# base widgets
# =============================================================================
class Panel(QWidget):
    radius = 6

    def __init__(self, v, parent=None, frayed=False, seed=3):
        super().__init__(parent)
        self.v, self.frayed, self.seed = v, frayed, seed

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        p.setPen(QPen(self.v.border(30), 1))
        p.setBrush(self.v.surface())
        if self.frayed:
            p.drawPath(frayed_path(r, self.seed))
        else:
            p.drawRoundedRect(r, self.radius, self.radius)


class _HoverButton(QAbstractButton):
    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v = v
        self.hov = 0.0
        self.setCursor(Qt.PointingHandCursor)
        self.setFocusPolicy(Qt.NoFocus)

    def _h(self, x):
        self.hov = x
        self.update()

    def enterEvent(self, e):
        animate(self, "h", self.hov, 1.0, 130, on_value=self._h)
        super().enterEvent(e)

    def leaveEvent(self, e):
        animate(self, "h", self.hov, 0.0, 190, on_value=self._h)
        super().leaveEvent(e)


class IconButton(_HoverButton):
    def __init__(self, v, name, tip="", size=34, parent=None, pad=0.26):
        super().__init__(v, parent)
        self.name, self.pad = name, pad
        self.setToolTip(tip)
        self.setFixedSize(size, size)

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        if self.hov > 0.01:
            p.setPen(Qt.NoPen)
            p.setBrush(with_alpha(QColor(220, 214, 232), 26 * self.hov))
            p.drawRoundedRect(QRectF(self.rect()).adjusted(2, 2, -2, -2), 4, 4)
        col = lerp_color(QColor(186, 180, 200, 175), QColor(242, 238, 250, 255), self.hov)
        m = self.width() * self.pad * (1.08 if self.isDown() else 1.0 - 0.05 * self.hov)
        r = QRectF(self.rect()).adjusted(m, m, -m, -m)
        if self.hov > 0.25:
            draw_glow_icon(p, self.name, r, col, col, spread=1.0)
        else:
            paint_icon(p, self.name, r, col)


class TransportButton(_HoverButton):
    def __init__(self, v, size=50, parent=None):
        super().__init__(v, parent)
        self.setFixedSize(size, size)
        self.playing = False

    def set_playing(self, on):
        if on != self.playing:
            self.playing = on
            self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(3, 3, -3, -3)
        clip = QPainterPath()
        clip.addEllipse(r)
        p.setPen(Qt.NoPen)
        p.setBrush(with_alpha(self.v.acc, 46 + 30 * self.hov))
        p.drawEllipse(r)
        p.save()
        p.setClipPath(clip)
        paint_worn(p, r, self.v.acc, 5, 0.8 + 0.2 * self.hov)
        p.restore()
        p.setPen(QPen(with_alpha(self.v.acc_l, 110 + 90 * self.hov), 1.2))
        p.setBrush(Qt.NoBrush)
        p.drawEllipse(r)
        m = r.width() * (0.30 if not self.isDown() else 0.33)
        draw_glow_icon(p, "pause" if self.playing else "play", r.adjusted(m, m, -m, -m),
                       QColor(246, 242, 255), self.v.acc_l, spread=0.8 if self.hov > 0.3 else 0.0)


class ActionButton(_HoverButton):
    def __init__(self, v, text, icon, filled=True, z=1.0, parent=None):
        super().__init__(v, parent)
        self.icon, self.filled, self.z = icon, filled, z
        self.setText(text)

    def setText(self, t):
        super().setText(t)
        z = self.z
        f = QFont(FONT, max(8, int(round(10 * z))))
        f.setBold(True)
        w = int(12 * z) + int(16 * z) + int(8 * z) + QFontMetrics(f).horizontalAdvance(t) + int(18 * z)
        self.setFixedSize(w, max(28, int(round(36 * z))))
        self.update()

    def paintEvent(self, e):
        z = self.z
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        if not self.isEnabled():
            p.setOpacity(0.38)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        clip = QPainterPath()
        clip.addRoundedRect(r, 3, 3)
        p.setPen(Qt.NoPen)
        if self.filled:
            p.setBrush(with_alpha(self.v.acc, 40 + 34 * self.hov))
            p.drawRoundedRect(r, 3, 3)
            p.save()
            p.setClipPath(clip)
            paint_worn(p, r, self.v.acc, 11, 0.78 + 0.22 * self.hov)
            p.restore()
            p.setPen(QPen(with_alpha(self.v.acc_l, 70 + 70 * self.hov), 1))
            p.setBrush(Qt.NoBrush)
            p.drawRoundedRect(r, 3, 3)
            fg = QColor(246, 242, 255)
        else:
            p.setBrush(QColor(255, 255, 255, int(8 + 12 * self.hov)))
            p.drawRoundedRect(r, 3, 3)
            p.setPen(QPen(self.v.border(int(28 + 36 * self.hov)), 1))
            p.setBrush(Qt.NoBrush)
            p.drawRoundedRect(r, 3, 3)
            fg = lerp_color(QColor(206, 200, 220), QColor(244, 240, 252), self.hov)
        isz = max(12.0, 16.0 * z)
        ico = QRectF(r.left() + 12.0 * z, r.center().y() - isz / 2, isz, isz)
        paint_icon(p, self.icon, ico, fg)
        f = QFont(FONT, max(8, int(round(10 * z))))
        f.setBold(True)
        p.setFont(f)
        draw_glow_text(p, QRectF(ico.right() + 8.0 * z, r.top(), r.width() - ico.right() - 8.0 * z, r.height()),
                       Qt.AlignVCenter | Qt.AlignLeft, self.text(), fg, self.v.acc_l,
                       spread=0.9, glow_alpha=16 if self.filled else 0)


class Bar(QWidget):
    """Thin slider 0..1 (seek, volume). Double click resets to `default`."""
    changed = Signal(float)
    released = Signal(float)

    def __init__(self, v, parent=None, color=None, default=None, height=16):
        super().__init__(parent)
        self.v, self.val, self.hov, self.drag = v, 0.0, 0.0, False
        self.color, self.default = color, default
        self.setFixedHeight(height)
        self.setCursor(Qt.PointingHandCursor)
        self.setMouseTracking(True)

    def set_value(self, x):
        if not self.drag:
            x = max(0.0, min(1.0, x))
            if abs(x - self.val) > 1e-4:
                self.val = x
                self.update()

    def _x(self, e):
        return max(0.0, min(1.0, (e.position().x() - 4) / max(1.0, self.width() - 8)))

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self.drag = True
            self.val = self._x(e)
            self.changed.emit(self.val)
            self.update()

    def mouseMoveEvent(self, e):
        if self.drag:
            self.val = self._x(e)
            self.changed.emit(self.val)
            self.update()

    def mouseReleaseEvent(self, e):
        if self.drag:
            self.drag = False
            self.released.emit(self.val)
            self.update()

    def mouseDoubleClickEvent(self, e):
        if self.default is not None:
            self.drag = False
            self.val = self.default
            self.changed.emit(self.val)
            self.released.emit(self.val)
            self.update()

    def _h(self, x):
        self.hov = x
        self.update()

    def enterEvent(self, e):
        animate(self, "h", self.hov, 1.0, 140, on_value=self._h)
        super().enterEvent(e)

    def leaveEvent(self, e):
        animate(self, "h", self.hov, 0.0, 200, on_value=self._h)
        super().leaveEvent(e)

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        m = 4
        w = max(1.0, self.width() - 2 * m)
        cy = self.height() / 2.0
        h = 2.6 + 2.2 * self.hov
        base = self.color or self.v.acc
        light = lerp_color(base, QColor(240, 234, 250), 0.35)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(255, 255, 255, 34))
        p.drawRect(QRectF(m, cy - h / 2, w, h))
        fw = w * self.val
        if fw > 0.5:
            p.setBrush(with_alpha(light, 34))
            p.drawRect(QRectF(m, cy - h / 2 - 1.5, fw, h + 3.0))
            g = QLinearGradient(m, 0, m + fw, 0)
            g.setColorAt(0.0, with_alpha(base, 215))
            g.setColorAt(1.0, light)
            p.setBrush(g)
            p.drawRect(QRectF(m, cy - h / 2, fw, h))
        if self.hov > 0.02 or self.drag:
            r = 3.5 + 1.8 * self.hov
            p.setBrush(QColor(238, 234, 248))
            p.drawEllipse(QPointF(m + fw, cy), r, r)


class Select(QAbstractButton):
    changed = Signal(object)

    def __init__(self, v, items=None, current=None, width=300, parent=None):
        super().__init__(parent)
        self.v, self.items, self.cur, self.hov = v, items or [], current, 0.0
        self.setFixedSize(width, 34)
        self.setCursor(Qt.PointingHandCursor)
        self.setFocusPolicy(Qt.NoFocus)
        self.clicked.connect(self._open)

    def set_items(self, items, current=None):
        self.items = list(items)
        if current is not None or self.cur is None:
            self.cur = current
        self.update()

    def set_current(self, value):
        self.cur = value
        self.update()

    def _label(self):
        for val, text in self.items:
            if val == self.cur:
                return text
        return self.items[0][1] if self.items else ""

    def _h(self, x):
        self.hov = x
        self.update()

    def enterEvent(self, e):
        animate(self, "h", self.hov, 1.0, 130, on_value=self._h)
        super().enterEvent(e)

    def leaveEvent(self, e):
        animate(self, "h", self.hov, 0.0, 190, on_value=self._h)
        super().leaveEvent(e)

    def _open(self):
        menu = QMenu(self)
        menu.setMinimumWidth(self.width())
        for i, (val, text) in enumerate(self.items):
            act = menu.addAction(("●  " if val == self.cur else "     ") + text)
            act.setData(i)
        act = menu.exec(self.mapToGlobal(QPoint(0, self.height() + 4)))
        if act is not None:
            val = self.items[act.data()][0]
            if val != self.cur:
                self.cur = val
                self.update()
                self.changed.emit(val)

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        p.setBrush(QColor(255, 255, 255, int(10 + 12 * self.hov)))
        p.setPen(QPen(self.v.border(int(34 + 40 * self.hov)), 1))
        p.drawRoundedRect(r, 3, 3)
        f = QFont(FONT, 10)
        p.setFont(f)
        txt = QFontMetrics(f).elidedText(self._label(), Qt.ElideRight, int(r.width() - 44))
        draw_glow_text(p, QRectF(r.left() + 12, r.top(), r.width() - 40, r.height()),
                       Qt.AlignVCenter | Qt.AlignLeft, txt, COL_TEXT, self.v.acc_l, spread=0, glow_alpha=0)
        paint_icon(p, "chevron", QRectF(r.right() - 28, r.center().y() - 8, 16, 16),
                   lerp_color(QColor(170, 164, 184), QColor(240, 236, 250), self.hov))


class CheckBox(QAbstractButton):
    """Square check box with a clear tick and a worn fill when checked."""

    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v, self.hov = v, 0.0
        self.setCheckable(True)
        self.setFixedSize(20, 20)
        self.setCursor(Qt.PointingHandCursor)
        self.setFocusPolicy(Qt.NoFocus)

    def _h(self, x):
        self.hov = x
        self.update()

    def enterEvent(self, e):
        animate(self, "h", self.hov, 1.0, 120, on_value=self._h)
        super().enterEvent(e)

    def leaveEvent(self, e):
        animate(self, "h", self.hov, 0.0, 180, on_value=self._h)
        super().leaveEvent(e)

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(1.5, 1.5, -1.5, -1.5)
        on = self.isChecked()
        p.setPen(QPen(with_alpha(self.v.acc_l, 190) if on else QColor(210, 202, 226, 60 + int(60 * self.hov)), 1.2))
        p.setBrush(with_alpha(self.v.acc, 70) if on else QColor(255, 255, 255, 10))
        p.drawRoundedRect(r, 3, 3)
        if on:
            clip = QPainterPath()
            clip.addRoundedRect(r, 3, 3)
            p.save()
            p.setClipPath(clip)
            paint_worn(p, r, self.v.acc, 13, 0.85)
            p.restore()
            paint_icon(p, "check", r.adjusted(2.5, 2.5, -2.5, -2.5), QColor(250, 246, 255), 2.0)


class AccentPicker(QWidget):
    changed = Signal(str)
    D, GAP = 24, 12

    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v = v
        n = len(ACCENT_PRESETS) + 1
        self.setFixedSize(n * self.D + (n - 1) * self.GAP, self.D + 6)
        self.setCursor(Qt.PointingHandCursor)

    def _rect(self, i):
        return QRectF(i * (self.D + self.GAP), 3, self.D, self.D)

    def mousePressEvent(self, e):
        for i in range(len(ACCENT_PRESETS) + 1):
            if self._rect(i).contains(e.position()):
                if i < len(ACCENT_PRESETS):
                    self.changed.emit(ACCENT_PRESETS[i])
                else:
                    c = QColorDialog.getColor(self.v.acc, self.window(), tr("pick_accent"))
                    if c.isValid():
                        self.changed.emit(c.name())
                break

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        cur = self.v.cfg["accent"].lower()
        for i, hx in enumerate(ACCENT_PRESETS):
            r = self._rect(i)
            c = QColor(hx)
            p.setPen(Qt.NoPen)
            p.setBrush(with_alpha(c, 230))
            p.drawEllipse(r.adjusted(3, 3, -3, -3))
            if hx.lower() == cur:
                p.setBrush(Qt.NoBrush)
                p.setPen(QPen(QColor(240, 236, 250, 220), 1.6))
                p.drawEllipse(r)
        r = self._rect(len(ACCENT_PRESETS))
        custom = cur not in [x.lower() for x in ACCENT_PRESETS]
        p.setPen(QPen(QColor(240, 236, 250, 220) if custom else QColor(210, 202, 226, 80), 1.4))
        p.setBrush(with_alpha(self.v.acc, 160) if custom else Qt.NoBrush)
        p.drawEllipse(r.adjusted(1.5, 1.5, -1.5, -1.5))
        if not custom:
            paint_icon(p, "plus", r.adjusted(6, 6, -6, -6), QColor(190, 184, 204), 1.5)


# =============================================================================
# sidebar
# =============================================================================
class NavButton(_HoverButton):
    def __init__(self, v, key, icon, parent=None):
        super().__init__(v, parent)
        self.key, self.icon, self.sel, self.compact = key, icon, 0.0, False
        self.setFixedHeight(40)

    def set_compact(self, on):
        self.compact = on
        self.setToolTip(tr(self.key) if on else "")
        self.update()

    def set_selected(self, on):
        animate(self, "s", self.sel, 1.0 if on else 0.0, 160, on_value=self._s)

    def _s(self, x):
        self.sel = x
        self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        if not self.isEnabled():
            p.setOpacity(0.35)
        r = QRectF(self.rect()).adjusted(8, 2, -8, -2)
        p.setPen(Qt.NoPen)
        if self.hov > 0.01:
            p.setBrush(QColor(255, 255, 255, int(9 * self.hov)))
            p.drawRoundedRect(r, 3, 3)
        if self.sel > 0.01:
            clip = QPainterPath()
            clip.addRoundedRect(r, 3, 3)
            p.save()
            p.setClipPath(clip)
            p.setBrush(with_alpha(self.v.acc, 34 * self.sel))
            p.drawRect(r)
            paint_worn(p, r, self.v.acc, 7, 0.5 * self.sel, fade=0.55)
            p.restore()
            p.setBrush(with_alpha(self.v.acc_l, 235 * self.sel))
            p.drawRect(QRectF(r.left(), r.center().y() - 10 * self.sel, 2, 20 * self.sel))
        col = lerp_color(QColor(168, 162, 182), QColor(244, 240, 252), max(self.sel, self.hov * 0.8))
        if self.compact:
            ico = QRectF(r.center().x() - 10, r.center().y() - 10, 20, 20)
        else:
            ico = QRectF(r.left() + 14, r.center().y() - 10, 20, 20)
        if self.sel > 0.5:
            draw_glow_icon(p, self.icon, ico, col, self.v.acc_l, spread=0.9)
        else:
            paint_icon(p, self.icon, ico, col)
        if not self.compact:
            f = QFont(FONT, 10)
            f.setBold(self.sel > 0.5)
            p.setFont(f)
            draw_glow_text(p, QRectF(ico.right() + 12, r.top(), r.width() - 50, r.height()),
                           Qt.AlignVCenter | Qt.AlignLeft, tr(self.key), col, self.v.acc_l,
                           spread=0.9, glow_alpha=20 if self.sel > 0.5 else 0)


class LogoBlock(QWidget):
    pulse = Signal()

    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v, self.compact = v, False
        self._n, self._t = 0, 0.0
        self.setFixedHeight(72)
        self.pm = QPixmap(str(resource_path("assets/icon.png")))

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton and QRectF(14 if self.compact else 18, 18, 34, 34).contains(e.position()):
            now = time.monotonic()
            self._n = self._n + 1 if now - self._t < 1.2 else 1
            self._t = now
            if self._n >= 5:
                self._n = 0
                self.pulse.emit()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.setRenderHint(QPainter.SmoothPixmapTransform)
        box = QRectF(14 if self.compact else 18, 18, 34, 34)
        path = QPainterPath()
        path.addRoundedRect(box, 7, 7)
        if not self.pm.isNull():
            p.save()
            p.setClipPath(path)
            p.drawPixmap(box.toRect(), self.pm)
            p.restore()
        else:
            p.setPen(Qt.NoPen)
            p.setBrush(with_alpha(self.v.acc, 140))
            p.drawPath(path)
            paint_icon(p, "split", box.adjusted(7, 7, -7, -7), QColor(246, 242, 255))
        p.setPen(QPen(QColor(210, 202, 226, 36), 1))
        p.setBrush(Qt.NoBrush)
        p.drawPath(path)
        if self.compact:
            return
        f = QFont(FONT, 12)
        f.setBold(True)
        p.setFont(f)
        draw_glow_text(p, QRectF(62, 17, 140, 22), Qt.AlignVCenter | Qt.AlignLeft, APP_NAME, COL_TEXT,
                       self.v.acc_l, spread=0, glow_alpha=0)
        p.setFont(QFont(FONT, 8))
        p.setPen(COL_DIM)
        p.drawText(QRectF(62, 39, 140, 18), Qt.AlignVCenter | Qt.AlignLeft, tr("tagline"))


class Sidebar(QWidget):
    navigate = Signal(int)
    W, WC = 212, 64

    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v, self.compact = v, False
        self.setFixedWidth(self.W)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 12)
        lay.setSpacing(2)
        self.logo = LogoBlock(v)
        lay.addWidget(self.logo)
        self.btns = []
        for i, (key, icon) in enumerate((("nav_split", "split"), ("nav_mixer", "mixer"), ("nav_settings", "gear"))):
            b = NavButton(v, key, icon)
            b.clicked.connect(lambda _=False, i=i: self.navigate.emit(i))
            lay.addWidget(b)
            self.btns.append(b)
        lay.addStretch(1)
        self.ver = mk_label(f"v{APP_VER}", 8, COL_DIM)
        self.ver.setContentsMargins(22, 0, 0, 0)
        lay.addWidget(self.ver)

    def set_compact(self, on):
        if on == self.compact:
            return
        self.compact = on
        self.setFixedWidth(self.WC if on else self.W)
        self.logo.compact = on
        self.logo.update()
        for b in self.btns:
            b.set_compact(on)
        self.ver.setVisible(not on)

    def set_current(self, i):
        for k, b in enumerate(self.btns):
            b.set_selected(k == i)

    def set_enabled(self, i, on):
        self.btns[i].setEnabled(on)

    def paintEvent(self, e):
        p = QPainter(self)
        p.fillRect(self.rect(), self.v.bg_side())
        p.fillRect(self.width() - 1, 0, 1, self.height(), self.v.border(20))

    def retranslate(self):
        self.logo.update()
        for b in self.btns:
            b.set_compact(self.compact)
            b.update()


# =============================================================================
# SPLIT page
# =============================================================================
class DropCard(QWidget):
    browse = Signal()
    dropped = Signal(object)

    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v = v
        self.name, self.info = "", ""
        self.hov = self.drag = 0.0
        self.setAcceptDrops(True)
        self.setCursor(Qt.PointingHandCursor)
        self.setMinimumHeight(190)

    def set_file(self, name, info):
        self.name, self.info = name, info
        self.update()

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self.browse.emit()

    def _h(self, x):
        self.hov = x
        self.update()

    def _d(self, x):
        self.drag = x
        self.update()

    def enterEvent(self, e):
        animate(self, "h", self.hov, 1.0, 130, on_value=self._h)

    def leaveEvent(self, e):
        animate(self, "h", self.hov, 0.0, 190, on_value=self._h)

    def dragEnterEvent(self, e):
        if e.mimeData().hasUrls():
            e.acceptProposedAction()
            animate(self, "d", self.drag, 1.0, 110, on_value=self._d)

    def dragLeaveEvent(self, e):
        animate(self, "d", self.drag, 0.0, 150, on_value=self._d)

    def dropEvent(self, e):
        animate(self, "d", self.drag, 0.0, 150, on_value=self._d)
        for u in e.mimeData().urls():
            pth = Path(u.toLocalFile())
            if pth.is_file():
                self.dropped.emit(pth)
                break

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(1.5, 1.5, -1.5, -1.5)
        a = max(self.hov * 0.6, self.drag)
        has = bool(self.name)
        path = frayed_path(r, seed=2, rough=0.8, step=9.0, cut=9.0)
        p.setPen(Qt.NoPen)
        p.setBrush(self.v.surface(11, 10, 15, 225))
        p.drawPath(path)
        p.save()
        p.setClipPath(path)
        paint_worn(p, r, self.v.acc, 4, 0.05 + 0.10 * a)
        p.restore()
        pen = QPen(with_alpha(self.v.acc_l, (60 + 110 * a) if not has else 96), 1.1)
        if not has:
            pen.setStyle(Qt.DashLine)
        p.setPen(pen)
        p.setBrush(Qt.NoBrush)
        p.drawPath(path)

        cx, cy = r.center().x(), r.center().y()
        ring = QRectF(cx - 26, cy - 70, 52, 52)
        p.setPen(QPen(with_alpha(self.v.acc_l, 90 + 100 * a), 1.2))
        p.drawEllipse(ring)
        ico = ring.adjusted(13, 13, -13, -13)
        col = lerp_color(self.v.acc_l, QColor(250, 246, 255), 0.25)
        if a > 0.3 or has:
            draw_glow_icon(p, "note" if has else "upload", ico, col, self.v.acc_l, spread=1.0, width=1.9)
        else:
            paint_icon(p, "note" if has else "upload", ico, col, 1.9)
        f = QFont(FONT, 13)
        f.setBold(True)
        p.setFont(f)
        title = tr("drop_release") if self.drag > 0.5 else (self.name if has else tr("drop_idle"))
        title = QFontMetrics(f).elidedText(title, Qt.ElideMiddle, int(r.width() - 60))
        draw_glow_text(p, QRectF(r.left() + 30, cy - 4, r.width() - 60, 30), Qt.AlignCenter, title,
                       self.v.acc_l if has else COL_TEXT, self.v.acc_l, spread=1.0, glow_alpha=20 if has else 0)
        p.setFont(QFont(FONT, 10))
        p.setPen(COL_SUB)
        p.drawText(QRectF(r.left() + 30, cy + 28, r.width() - 60, 22), Qt.AlignCenter,
                   self.info if has else tr("drop_formats"))
        if has:
            p.setFont(QFont(FONT, 9))
            p.setPen(with_alpha(COL_DIM, 150 + 100 * self.hov))
            p.drawText(QRectF(r.left() + 30, cy + 54, r.width() - 60, 20), Qt.AlignCenter, tr("drop_change"))


class UploadView(QWidget, Tr):
    def __init__(self, v):
        super().__init__()
        self._init_tr()
        self.v = v
        self.path: Path | None = None
        lay = QVBoxLayout(self)
        lay.setContentsMargins(32, 26, 32, 24)
        lay.setSpacing(0)

        self.title = self.T(mk_label("", 20, COL_TEXT, True), "title_split")
        apply_soft_text(self.title)
        lay.addWidget(self.title)
        lay.addSpacing(6)
        self.sub = self.T(mk_label("", 10.5, COL_SUB, wrap=True), "sub_split")
        lay.addWidget(self.sub)
        lay.addSpacing(20)

        self.card = DropCard(v)
        self.card.browse.connect(self.browse)
        self.card.dropped.connect(self.set_file)
        lay.addWidget(self.card, 1)
        lay.addSpacing(18)

        row = QHBoxLayout()
        row.setSpacing(12)
        self.mode_lab = self.T(mk_label("", 10, COL_SUB), "stems_label")
        row.addWidget(self.mode_lab)
        self.mode = Select(v, [], "6", width=200)
        self.mode.changed.connect(self._stems_changed)
        row.addWidget(self.mode)
        row.addSpacing(10)
        self.q_lab = self.T(mk_label("", 10, COL_SUB), "quality_label")
        row.addWidget(self.q_lab)
        self.qual = Select(v, [], "std", width=150)
        self.qual.changed.connect(self._qual_changed)
        row.addWidget(self.qual)
        row.addStretch(1)
        lay.addLayout(row)
        lay.addSpacing(8)
        self.desc = mk_label("", 9, COL_SUB, cls=ElidedLabel)
        lay.addWidget(self.desc)
        self.rl_hint = mk_label("", 9, COL_DIM, cls=ElidedLabel)
        lay.addWidget(self.rl_hint)
        lay.addSpacing(2)

        self.note = mk_label("", 9, COL_DIM, cls=ElidedLabel)
        lay.addWidget(self.note)
        self.est = mk_label("", 9, COL_SUB, cls=ElidedLabel)
        lay.addWidget(self.est)
        self.warn = mk_label("", 9, QColor(214, 168, 112), cls=ElidedLabel)
        lay.addWidget(self.warn)
        lay.addSpacing(16)

        bottom = QHBoxLayout()
        self.resplit = ActionButton(v, "", "play", filled=False)
        self.resplit.clicked.connect(lambda: self.v.start_split(self.path, force=True))
        bottom.addWidget(self.resplit)
        bottom.addStretch(1)
        self.go = ActionButton(v, "", "play", filled=True, z=1.25)
        self.go.clicked.connect(lambda: self.v.start_split(self.path, force=False))
        bottom.addWidget(self.go)
        lay.addLayout(bottom)
        self.refresh()

    def retranslate(self):
        self.retr()
        self.refresh()
        self.card.update()

    # ---- file handling
    def browse(self):
        flt = (f"{tr('pick_audio')} (*.mp3 *.wav *.flac *.ogg *.m4a *.aac *.wma *.opus *.aiff);;"
               f"{tr('pick_all')} (*.*)")
        fp, _ = QFileDialog.getOpenFileName(self, tr("pick_title"), self.v.cfg.get("last_dir", ""), flt)
        if fp:
            self.set_file(Path(fp))

    def set_file(self, path):
        path = Path(path)
        if not path.is_file():
            QMessageBox.warning(self, tr("err_title"), tr("err_nofile"))
            return
        self.path = path
        self.v.cfg["last_dir"] = str(path.parent)
        try:
            self.dur = sf.info(str(path)).duration
            dur = f"  •  {fmt_time(self.dur)}"
        except Exception:
            self.dur = None
            dur = ""
        size = path.stat().st_size / (1024 * 1024)
        self.card.set_file(path.name, f"{size:.1f} MB{dur}")
        self.refresh()

    def _stems_changed(self, val):
        _, q = MODE_PARTS[norm_mode(self.v.cfg["mode"])]
        self.v.cfg["mode"] = MODE_MAP[(val, q)]
        self.refresh()

    def _qual_changed(self, val):
        g, _ = MODE_PARTS[norm_mode(self.v.cfg["mode"])]
        self.v.cfg["mode"] = MODE_MAP[(g, val)]
        self.refresh()

    def refresh(self):
        if self.v.cfg.get("out_mode") == "custom" and self.v.cfg.get("out_folder"):
            self.sub.setText(tr("sub_split_folder", path=self.v.cfg["out_folder"]))
        else:
            self.sub.setText(tr("sub_split"))
        self.v.cfg["mode"] = norm_mode(self.v.cfg["mode"])
        grp, qual = MODE_PARTS[self.v.cfg["mode"]]
        self.mode.set_items([(g, tr("stems_" + g)) for g in ("6", "4", "2", "rl")], grp)
        self.qual.set_items([(q, tr("q_" + q)) for q in ("std", "hq", "max")], qual)
        pm = mode_params(self.v.cfg["mode"])
        ft = tr("q_ft") if MODES[self.v.cfg["mode"]]["model"] == "htdemucs_ft" else ""
        self.desc.setText(tr("stems_d_" + grp) + "  ·  " + tr("q_d_" + qual, s=pm["shifts"], o=f"{pm['overlap']:g}", ft=ft))
        self.rl_hint.setText(tr("rl_hint") if grp == "rl" else "")
        self.rl_hint.setVisible(grp == "rl")
        has = self.path is not None
        cached = bool(has and cached_stems(self.path, self.v.cfg["mode"]))
        self.go.setEnabled(has)
        self.go.icon = "folder" if cached else "play"
        self.go.setText(tr("btn_open") if cached else tr("btn_split"))
        self.resplit.setVisible(cached)
        self.resplit.setText(tr("btn_resplit"))
        if has:
            reuse = bool(not cached and rl_reuse_files(self.path, self.v.cfg["mode"]))
            txt = (tr("cache_found") if cached else tr("rl_reuse") if reuse
                   else tr("out_folder", path=out_dir_for(self.path, self.v.cfg["mode"])))
            self.note.setText(txt)
        else:
            self.note.setText("")
        self._update_estimate(cached)

    def _update_estimate(self, cached):
        est, warn = "", ""
        mode = self.v.cfg["mode"]
        dev = self.v.device_kind()
        dur = getattr(self, "dur", None)
        reuse = bool(self.path is not None and rl_reuse_files(self.path, mode))
        if self.path is not None and not cached and not reuse and dev:
            if dur:
                sec, exact = estimate_seconds(mode, dur, dev, self.v.cfg.get("speed", {}))
                est = tr("est" if exact else "est_rough", t=fmt_eta(sec))
                if wants_24bit(self.path, mode):
                    est += tr("bits24")
                if dev == "cpu" and sec >= 600:
                    warn = tr("warn_cpu")
            elif dev == "cpu" and work_units(mode) >= 8:
                warn = tr("warn_cpu")
        self.est.setText(est)
        self.est.setVisible(bool(est))
        self.warn.setText(warn)
        self.warn.setVisible(bool(warn))


class ProgressLine(QWidget):
    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v, self.val = v, 0.0
        self.setFixedHeight(12)

    def set_value(self, x, instant=False):
        if instant:
            self.val = x
            self.update()
        else:
            animate(self, "v", self.val, x, 260, on_value=self._s)

    def _s(self, x):
        self.val = x
        self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect())
        cy = r.center().y()
        bar = QRectF(0, cy - 2.5, r.width(), 5)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(255, 255, 255, 20))
        p.drawRoundedRect(bar, 2, 2)
        fw = r.width() * max(0.0, min(1.0, self.val))
        if fw > 1:
            p.save()
            p.setClipRect(QRectF(0, cy - 2.5, fw, 5))
            p.setBrush(with_alpha(self.v.acc, 80))
            p.drawRect(bar)
            paint_worn(p, bar, self.v.acc_l, 9, 0.95)
            p.restore()
            p.setPen(QPen(self.v.acc_l, 1.5))
            p.drawLine(QPointF(fw, cy - 5), QPointF(fw, cy + 5))


class StageRow(QWidget):
    KEYS = ("stage_model", "stage_sep", "stage_save")

    def __init__(self, v, parent=None):
        super().__init__(parent)
        self.v, self.idx = v, 0
        self.setFixedHeight(54)

    def set_stage(self, i):
        if i != self.idx:
            self.idx = i
            self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        n = len(self.KEYS)
        w = self.width()
        xs = [w * (i + 0.5) / n for i in range(n)]
        for i in range(n - 1):
            done = self.idx > i
            p.setPen(QPen(with_alpha(self.v.acc_l, 150) if done else QColor(255, 255, 255, 26), 1.4))
            p.drawLine(QPointF(xs[i] + 16, 14), QPointF(xs[i + 1] - 16, 14))
        for i, x in enumerate(xs):
            c = QRectF(x - 9, 5, 18, 18)
            done, act = self.idx > i, self.idx == i
            if done:
                p.setPen(Qt.NoPen)
                p.setBrush(with_alpha(self.v.acc, 200))
                p.drawEllipse(c)
                paint_icon(p, "check", c.adjusted(3.5, 3.5, -3.5, -3.5), QColor(250, 246, 255), 1.6)
            elif act:
                p.setPen(QPen(self.v.acc_l, 1.6))
                p.setBrush(with_alpha(self.v.acc, 90))
                p.drawEllipse(c)
                p.setPen(Qt.NoPen)
                p.setBrush(self.v.acc_l)
                p.drawEllipse(c.center(), 3.2, 3.2)
            else:
                p.setPen(QPen(QColor(210, 202, 226, 55), 1.2))
                p.setBrush(Qt.NoBrush)
                p.drawEllipse(c)
            p.setFont(QFont(FONT, 9))
            p.setPen(COL_TEXT if (act or done) else COL_DIM)
            p.drawText(QRectF(x - 70, 28, 140, 20), Qt.AlignCenter, tr(self.KEYS[i]))


class ProgressView(QWidget, Tr):
    def __init__(self, v):
        super().__init__()
        self._init_tr()
        self.v = v
        self.name = ""
        self.last = (0.0, "model", -1.0, -1)
        outer = QVBoxLayout(self)
        outer.setContentsMargins(32, 24, 32, 24)
        outer.addStretch(1)
        self.card = Panel(v, frayed=True, seed=5)
        self.card.setMaximumWidth(680)
        cl = QVBoxLayout(self.card)
        cl.setContentsMargins(34, 28, 34, 24)
        cl.setSpacing(0)

        self.name_lab = mk_label("", 13, COL_TEXT, True, cls=ElidedLabel)
        self.name_lab.setAlignment(Qt.AlignCenter)
        apply_soft_text(self.name_lab)
        cl.addWidget(self.name_lab)
        cl.addSpacing(6)
        self.status = mk_label("", 10, COL_SUB)
        self.status.setAlignment(Qt.AlignCenter)
        cl.addWidget(self.status)
        cl.addSpacing(14)
        self.percent = mk_label("0%", 40, self.v.acc_l, True)
        self.percent.setObjectName("percent")
        self.percent.setAlignment(Qt.AlignCenter)
        apply_soft_text(self.percent, blur=14)
        cl.addWidget(self.percent)
        cl.addSpacing(10)
        self.line = ProgressLine(v)
        cl.addWidget(self.line)
        cl.addSpacing(12)
        self.stages = StageRow(v)
        cl.addWidget(self.stages)
        self.eta = mk_label("", 9.5, COL_SUB)
        self.eta.setAlignment(Qt.AlignCenter)
        cl.addWidget(self.eta)
        cl.addSpacing(4)
        self.detail = mk_label("", 9.5, COL_TEXT)
        self.detail.setAlignment(Qt.AlignCenter)
        cl.addWidget(self.detail)
        self.detail2 = mk_label("", 9, COL_DIM)
        self.detail2.setAlignment(Qt.AlignCenter)
        cl.addWidget(self.detail2)
        self.info, self.cfg_info = None, None
        cl.addSpacing(6)
        self.hint = self.T(mk_label("", 9, COL_DIM), "hint_first")
        self.hint.setAlignment(Qt.AlignCenter)
        cl.addWidget(self.hint)
        cl.addSpacing(12)
        arow = QHBoxLayout()
        arow.setSpacing(12)
        arow.addStretch(1)
        self.after_lab = self.T(mk_label("", 9.5, COL_SUB), "after_label")
        arow.addWidget(self.after_lab)
        self.after = Select(v, [], "none", 230)
        self.after.changed.connect(self._after_changed)
        arow.addWidget(self.after)
        arow.addStretch(1)
        cl.addLayout(arow)
        self.refresh_after()
        cl.addSpacing(14)
        row = QHBoxLayout()
        row.addStretch(1)
        self.cancel = ActionButton(v, "", "close", filled=False)
        self.T(self.cancel, "btn_cancel")
        row.addWidget(self.cancel)
        row.addStretch(1)
        cl.addLayout(row)

        wrap = QHBoxLayout()
        wrap.addStretch(1)
        wrap.addWidget(self.card, 1000)
        wrap.addStretch(1)
        outer.addLayout(wrap)
        outer.addStretch(1)

    def recolor(self):
        c = self.v.acc_l
        self.percent.setStyleSheet(f"color: rgba({c.red()},{c.green()},{c.blue()},255); background: transparent;")

    def begin(self, name):
        self.name = name
        self.name_lab.setText(tr("processing", name=name))
        self.line.set_value(0.0, instant=True)
        self.percent.setText("0%")
        self.cancel.setEnabled(True)
        self.update_progress(0.0, "model", -1.0, -1)
        self.info, self.cfg_info = None, None
        self.detail.setText("")
        self.detail2.setText("")
        self.v.after_action = "none"          # the "when finished" choice is for one run only
        self.refresh_after()

    def retranslate(self):
        self.retr()
        if self.name:
            self.name_lab.setText(tr("processing", name=self.name))
        self.update_progress(*self.last)
        self.refresh_after()
        self._show_info()

    def refresh_after(self):
        win = os.name == "nt"
        self.after_lab.setVisible(win)
        self.after.setVisible(win)
        self.after.set_items([("none", tr("after_none")), ("sleep", tr("after_o_sleep")),
                              ("off", tr("after_o_off"))], getattr(self.v, "after_action", "none"))

    def _after_changed(self, val):
        self.v.after_action = val

    def set_info(self, d):
        if d.get("kind") == "cfg":
            self.cfg_info = d
        else:
            self.info = d
        self._show_info()

    def _show_info(self):
        c, d = self.cfg_info, self.info
        if c:
            dev = tr("dev_gpu_short") if c["dev"] == "cuda" else tr("dev_cpu_short")
            self.detail2.setText(tr("d_cfg", dev=dev, nb=c["nb"], s=c["shifts"], o=f"{c['overlap']:g}",
                                    bits=tr("bits24") if c["bits24"] else ""))
        if not d:
            return
        if d["kind"] == "save":
            self.detail.setText(tr("st_save_n", i=d["i"], n=d["n"], name=tr("stem_" + d["name"])))
        elif d["kind"] == "sep":
            parts = []
            if d["nb"] > 1:
                parts.append(tr("d_model", i=d["model"], n=d["nb"]))
            if d["shifts"] > 1:
                parts.append(tr("d_shift", i=d["shift"], n=d["shifts"]))
            parts.append(tr("d_part", pct=d["part"]))
            parts.append(tr("d_elapsed", t=fmt_time(d["elapsed"])))
            self.detail.setText("  ·  ".join(parts))

    def set_cancelling(self):
        self.cancel.setEnabled(False)
        self.status.setText(tr("st_cancel"))

    def update_progress(self, frac, stage, eta, pct):
        self.last = (frac, stage, eta, pct)
        self.percent.setText(f"{int(round(frac * 100))}%")
        self.line.set_value(frac)
        if stage == "model":
            self.status.setText(tr("st_download", pct=pct) if pct >= 0 else tr("st_prepare"))
            self.stages.set_stage(0)
        elif stage == "sep":
            self.status.setText(tr("st_sep"))
            self.stages.set_stage(1)
        elif stage == "save":
            self.status.setText(tr("st_save"))
            self.stages.set_stage(2)
        else:
            self.status.setText(tr("st_load"))
            self.stages.set_stage(2)
        if stage == "sep":
            self.eta.setText(tr("eta", t=fmt_eta(eta)) if eta >= 0 else tr("eta_calc"))
        else:
            self.eta.setText("")


class SplitPage(QWidget):
    def __init__(self, v):
        super().__init__()
        self.v = v
        lay = QVBoxLayout(self)
        lay.setContentsMargins(0, 0, 0, 0)
        self.stack = QStackedWidget()
        lay.addWidget(self.stack)
        self.upload = UploadView(v)
        self.progress = ProgressView(v)
        self.stack.addWidget(self.upload)
        self.stack.addWidget(self.progress)

    def show_upload(self):
        self.upload.refresh()
        self.stack.setCurrentIndex(0)

    def show_progress(self):
        self.stack.setCurrentIndex(1)

    def retranslate(self):
        self.upload.retranslate()
        self.progress.retranslate()


# =============================================================================
# MIXER page
# =============================================================================
def resample_peaks(peaks, n):
    m = len(peaks)
    if m == 0:
        return np.zeros(n, np.float32)
    if n >= m:
        return np.interp(np.linspace(0, m - 1, n), np.arange(m), peaks).astype(np.float32)
    edges = np.linspace(0, m, n + 1).astype(np.int64)[:-1]
    return np.maximum.reduceat(peaks, np.minimum(edges, m - 1))


class WaveView(QWidget):
    seek = Signal(float)

    def __init__(self, v, color, peaks, parent=None):
        super().__init__(parent)
        self.v, self.color, self.peaks = v, QColor(color), peaks
        self.scale = 1.0 / max(float(peaks.max()) if len(peaks) else 1.0, 0.02)
        self.ratio, self.dim, self.hover_x = 0.0, 0.0, -1.0
        self._pm, self._key = None, None
        self.setCursor(Qt.PointingHandCursor)
        self.setMouseTracking(True)

    def set_ratio(self, r):
        if int(r * self.width()) != int(self.ratio * self.width()):
            self.ratio = r
            self.update()
        else:
            self.ratio = r

    def set_dim(self, d):
        if d != self.dim:
            self.dim = d
            self.update()

    def _build(self):
        w, h = self.width(), self.height()
        dpr = self.devicePixelRatioF()
        pm = QPixmap(int(w * dpr), int(h * dpr))
        pm.setDevicePixelRatio(dpr)
        pm.fill(Qt.transparent)
        p = QPainter(pm)
        p.setRenderHint(QPainter.Antialiasing)
        n = max(1, w // 3)
        vals = resample_peaks(self.peaks, n) * self.scale
        pen = QPen(self.color, 2)
        pen.setCapStyle(Qt.RoundCap)
        p.setPen(pen)
        mid = h / 2.0
        for i, a in enumerate(vals):
            bh = max(2.0, min(1.0, float(a) ** 0.85) * (h - 6))
            x = i * 3 + 1.5
            p.drawLine(QPointF(x, mid - bh / 2), QPointF(x, mid + bh / 2))
        p.end()
        self._pm, self._key = pm, (w, h, dpr)

    def paintEvent(self, e):
        w, h = self.width(), self.height()
        if self._key != (w, h, self.devicePixelRatioF()):
            self._build()
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(255, 255, 255, 8))
        p.drawRoundedRect(QRectF(self.rect()), 4, 4)
        k = 1.0 - 0.62 * self.dim
        px = self.ratio * w
        p.setOpacity(0.34 * k)
        p.drawPixmap(0, 0, self._pm)
        p.save()
        p.setClipRect(QRectF(0, 0, px, h))
        p.setOpacity(1.0 * k)
        p.drawPixmap(0, 0, self._pm)
        p.restore()
        p.setOpacity(1.0)
        if self.hover_x >= 0:
            p.setPen(QPen(QColor(255, 255, 255, 40), 1))
            p.drawLine(QPointF(self.hover_x, 0), QPointF(self.hover_x, h))
        p.setPen(QPen(with_alpha(self.color, 70), 3))
        p.drawLine(QPointF(px, 0), QPointF(px, h))
        p.setPen(QPen(QColor(255, 255, 255, int(235 * k + 20)), 1.2))
        p.drawLine(QPointF(px, 0), QPointF(px, h))

    def _emit(self, e):
        self.seek.emit(max(0.0, min(1.0, e.position().x() / max(1, self.width()))))

    def mousePressEvent(self, e):
        if e.button() == Qt.LeftButton:
            self._emit(e)

    def mouseMoveEvent(self, e):
        self.hover_x = e.position().x()
        if e.buttons() & Qt.LeftButton:
            self._emit(e)
        self.update()

    def leaveEvent(self, e):
        self.hover_x = -1.0
        self.update()


class Meter(QWidget):
    N = 30

    def __init__(self, v, color, parent=None):
        super().__init__(parent)
        self.v, self.color, self.val = v, QColor(color), 0.0
        self.setFixedHeight(5)

    def set_level(self, x):
        nv = max(min(1.0, x), self.val * 0.80)
        if nv < 0.004:
            nv = 0.0
        if abs(nv - self.val) > 0.004:
            self.val = nv
            self.update()

    def paintEvent(self, e):
        p = QPainter(self)
        p.setPen(Qt.NoPen)
        w, h = self.width(), self.height()
        seg = w / self.N
        lit = int(round(self.val ** 0.6 * self.N))
        for i in range(self.N):
            if i < lit:
                c = QColor(235, 90, 100) if i >= self.N * 0.9 else with_alpha(self.color, 235)
            else:
                c = QColor(255, 255, 255, 14)
            p.setBrush(c)
            p.drawRect(QRectF(i * seg, 0, max(1.0, seg - 2), h))


class Chip(_HoverButton):
    """M / S toggle."""

    def __init__(self, v, letter, on_color, parent=None):
        super().__init__(v, parent)
        self.letter, self.on_color = letter, on_color
        self.setCheckable(True)
        self.setFixedSize(30, 24)

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        on = self.isChecked()
        p.setPen(QPen(with_alpha(self.on_color, 190) if on else QColor(210, 202, 226, 34 + int(30 * self.hov)), 1))
        p.setBrush(with_alpha(self.on_color, 60) if on else QColor(255, 255, 255, 10 + int(12 * self.hov)))
        p.drawRoundedRect(r, 3, 3)
        if on:
            clip = QPainterPath()
            clip.addRoundedRect(r, 3, 3)
            p.save()
            p.setClipPath(clip)
            paint_worn(p, r, self.on_color, ord(self.letter), 0.8)
            p.restore()
        f = QFont(FONT, 8)
        f.setBold(True)
        p.setFont(f)
        draw_glow_text(p, r, Qt.AlignCenter, self.letter, QColor(250, 246, 255) if on else QColor(190, 184, 204),
                       self.on_color, spread=0.8, glow_alpha=22 if on else 0)


class TrackRow(QWidget):
    LEFT = 290

    def __init__(self, v, idx, track, page):
        super().__init__()
        self.v, self.idx, self.page, self.t = v, idx, page, track
        self.sel, self.audible = False, True
        self._press = None
        col = QColor(track["color"])
        self.setFixedHeight(92)

        self.mute = Chip(v, "M", COL_MUTE, self)
        self.mute.setChecked(track["muted"])
        self.mute.setToolTip("M")
        self.mute.clicked.connect(lambda: page.toggle_mute(self.idx))
        self.solo = Chip(v, "S", COL_SOLO, self)
        self.solo.setChecked(track["solo"])
        self.solo.setToolTip("S")
        self.solo.clicked.connect(lambda: page.toggle_solo(self.idx))
        self.vol = Bar(v, self, color=col, default=1.0)
        self.vol.val = track["volume"]
        self.vol.changed.connect(self._vol)
        self.meter = Meter(v, col, self)
        self.wave = WaveView(v, track["color"], track["peaks"], self)
        self.wave.seek.connect(page.seek_ratio)
        self.mute.move(16, 40)
        self.solo.move(52, 40)
        self.vol.setGeometry(94, 40, self.LEFT - 94 - 62, 24)
        self.meter.setGeometry(16, 74, self.LEFT - 32, 5)

    def _vol(self, x):
        self.t["volume"] = x
        self.update()

    def resizeEvent(self, e):
        self.wave.setGeometry(self.LEFT + 6, 10, max(10, self.width() - self.LEFT - 18), self.height() - 20)

    def set_state(self, selected, audible):
        self.sel, self.audible = selected, audible
        self.mute.setChecked(self.t["muted"])
        self.solo.setChecked(self.t["solo"])
        self.wave.set_dim(0.0 if audible else 1.0)
        self.update()

    def mousePressEvent(self, e):
        self._press = None
        if e.position().x() < self.LEFT:
            self.page.select(self.idx)
            if e.button() == Qt.LeftButton:
                self._press = e.position().toPoint()

    def mouseMoveEvent(self, e):
        if (self._press is not None and (e.buttons() & Qt.LeftButton)
                and (e.position().toPoint() - self._press).manhattanLength() >= QApplication.startDragDistance()):
            self._press = None
            self._start_drag()

    def mouseReleaseEvent(self, e):
        self._press = None

    def _stem_name(self):
        key = self.t["key"]
        return tr(f"stem_{key}") if f"stem_{key}" in STR["en"] else key.capitalize()

    def _drag_pixmap(self, name):
        col = QColor(self.t["color"])
        f = QFont(FONT, 10)
        f.setBold(True)
        w, h = QFontMetrics(f).horizontalAdvance(name) + 46, 34
        dpr = self.devicePixelRatioF()
        pm = QPixmap(int(w * dpr), int(h * dpr))
        pm.setDevicePixelRatio(dpr)
        pm.fill(Qt.transparent)
        p = QPainter(pm)
        p.setRenderHint(QPainter.Antialiasing)
        p.setPen(QPen(with_alpha(col, 200), 1))
        p.setBrush(QColor(14, 13, 20, 240))
        p.drawRoundedRect(QRectF(0.5, 0.5, w - 1, h - 1), 5, 5)
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        p.drawEllipse(QPointF(16, h / 2), 4, 4)
        p.setFont(f)
        p.setPen(COL_TEXT)
        p.drawText(QRectF(30, 0, w - 36, h), Qt.AlignVCenter | Qt.AlignLeft, name)
        p.end()
        return pm

    def _start_drag(self):
        path = Path(str(self.t.get("path", "")))
        if not path.is_file():
            return
        md = QMimeData()
        md.setUrls([QUrl.fromLocalFile(str(path))])
        drag = QDrag(self)
        drag.setMimeData(md)
        drag.setPixmap(self._drag_pixmap(self._stem_name()))
        drag.setHotSpot(QPoint(18, 17))
        win = self.window()
        win._internal_drag = True
        try:
            drag.exec(Qt.CopyAction)
        finally:
            win._internal_drag = False

    def paintEvent(self, e):
        p = QPainter(self)
        p.setRenderHint(QPainter.Antialiasing)
        r = QRectF(self.rect()).adjusted(0.5, 0.5, -0.5, -0.5)
        col = QColor(self.t["color"])
        p.setPen(QPen(with_alpha(col, 110) if self.sel else self.v.border(26), 1))
        p.setBrush(self.v.surface(13, 12, 18, 225) if self.audible else self.v.surface(9, 8, 12, 225))
        p.drawRoundedRect(r, 5, 5)
        if self.sel:
            p.setPen(Qt.NoPen)
            p.setBrush(with_alpha(col, 200))
            p.drawRect(QRectF(r.left() + 1, r.top() + 10, 2, r.height() - 20))
        if not self.audible:
            p.setOpacity(0.5)
        p.setPen(Qt.NoPen)
        p.setBrush(col)
        p.drawEllipse(QPointF(22, 22), 4, 4)
        f = QFont(FONT, 10)
        f.setBold(True)
        p.setFont(f)
        key = self.t["key"]
        name = tr(f"stem_{key}") if f"stem_{key}" in STR["en"] else key.capitalize()
        draw_glow_text(p, QRectF(34, 10, self.LEFT - 90, 24), Qt.AlignVCenter | Qt.AlignLeft, name,
                       COL_TEXT, col, spread=0.9, glow_alpha=22 if self.sel else 0)
        p.setFont(QFont(FONT, 9))
        p.setPen(COL_SUB)
        p.drawText(QRectF(self.LEFT - 62, 40, 50, 24), Qt.AlignVCenter | Qt.AlignRight,
                   f"{int(round(self.t['volume'] * 100))}%")
        p.setPen(Qt.NoPen)
        p.setBrush(QColor(255, 255, 255, 38))
        for gx in (0, 5):
            for gy in (0, 5, 10):
                p.drawEllipse(QPointF(self.LEFT - 24 + gx, 16 + gy), 1.2, 1.2)
        p.setOpacity(1.0)
        p.setPen(QPen(QColor(255, 255, 255, 14), 1))
        p.drawLine(QPointF(self.LEFT, 12), QPointF(self.LEFT, self.height() - 12))


class MixerPage(QWidget, Tr):
    def __init__(self, v):
        super().__init__()
        self._init_tr()
        self.v = v
        self.rows: list[TrackRow] = []
        self.selected = 0
        self.title_text = ""
        outer = QVBoxLayout(self)
        outer.setContentsMargins(0, 0, 0, 0)
        self.stack = QStackedWidget()
        outer.addWidget(self.stack)

        # -- empty state
        empty = QWidget()
        el = QVBoxLayout(empty)
        el.addStretch(1)
        self.empty_lab = self.T(mk_label("", 12, COL_SUB, wrap=True), "mixer_empty")
        self.empty_lab.setAlignment(Qt.AlignCenter)
        el.addWidget(self.empty_lab)
        el.addSpacing(16)
        h = QHBoxLayout()
        h.addStretch(1)
        self.goto = ActionButton(v, "", "split", filled=True)
        self.T(self.goto, "btn_goto_split")
        self.goto.clicked.connect(lambda: v.goto(0))
        h.addWidget(self.goto)
        h.addStretch(1)
        el.addLayout(h)
        el.addStretch(2)
        self.stack.addWidget(empty)

        # -- mixer
        main = QWidget()
        ml = QVBoxLayout(main)
        ml.setContentsMargins(32, 24, 32, 20)
        ml.setSpacing(0)
        head = QHBoxLayout()
        col = QVBoxLayout()
        col.setSpacing(2)
        self.name_lab = mk_label("", 17, COL_TEXT, True, cls=ElidedLabel)
        apply_soft_text(self.name_lab)
        self.dir_lab = mk_label("", 9, COL_DIM, cls=ElidedLabel)
        col.addWidget(self.name_lab)
        col.addWidget(self.dir_lab)
        head.addLayout(col, 1)
        self.folder_btn = ActionButton(v, "", "folder", filled=False)
        self.T(self.folder_btn, "btn_folder")
        self.folder_btn.clicked.connect(v.open_output_folder)
        head.addWidget(self.folder_btn)
        ml.addLayout(head)
        ml.addSpacing(16)

        self.scroll = QScrollArea()
        self.scroll.setWidgetResizable(True)
        self.scroll.setFrameShape(QScrollArea.NoFrame)
        self.scroll.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        holder = QWidget()
        self.rows_lay = QVBoxLayout(holder)
        self.rows_lay.setContentsMargins(0, 0, 6, 0)
        self.rows_lay.setSpacing(8)
        self.rows_lay.addStretch(1)
        self.scroll.setWidget(holder)
        ml.addWidget(self.scroll, 1)
        ml.addSpacing(14)

        tp = Panel(v)
        tp.setFixedHeight(76)
        tl = QHBoxLayout(tp)
        tl.setContentsMargins(18, 0, 22, 0)
        tl.setSpacing(10)
        self.play = TransportButton(v, 50)
        self.play.setToolTip(tr("tip_play"))
        self.play.clicked.connect(self.toggle_play)
        tl.addWidget(self.play)
        self.stop_btn = IconButton(v, "stop", tr("tip_stop"), 38)
        self.stop_btn.clicked.connect(self.stop)
        tl.addWidget(self.stop_btn)
        tl.addSpacing(6)
        self.t_cur = mk_label("00:00", 10.5, COL_TEXT, True, mono=True)
        self.t_cur.setMinimumWidth(48)
        tl.addWidget(self.t_cur)
        self.seek = Bar(v)
        self.seek.changed.connect(lambda x: self.t_cur.setText(fmt_time(x * self.v.engine.get_progress()[1])))
        self.seek.released.connect(self.v.engine.seek)
        tl.addWidget(self.seek, 1)
        self.t_tot = mk_label("00:00", 10.5, COL_SUB, mono=True)
        self.t_tot.setMinimumWidth(48)
        tl.addWidget(self.t_tot)
        tl.addSpacing(16)
        ico = IconButton(v, "volume", "", 28, pad=0.18)
        ico.setCursor(Qt.ArrowCursor)
        tl.addWidget(ico)
        self.master = Bar(v, default=1.0)
        self.master.setFixedWidth(110)
        self.master.val = v.cfg.get("master", 1.0)
        self.master.changed.connect(self._master)
        self.master.setToolTip(tr("master"))
        tl.addWidget(self.master)
        ml.addWidget(tp)
        self.stack.addWidget(main)

    # ---- build
    def rebuild(self):
        for r in self.rows:
            r.setParent(None)
            r.deleteLater()
        self.rows = []
        eng = self.v.engine
        self.stack.setCurrentIndex(1 if eng.tracks else 0)
        for i, t in enumerate(eng.tracks):
            row = TrackRow(self.v, i, t, self)
            self.rows_lay.insertWidget(i, row)
            self.rows.append(row)
        self.selected = 0
        self.refresh_states()
        eng.master = self.master.val
        self.title_text = self.v.track_path.name if self.v.track_path else ""
        self.name_lab.setText(self.title_text)
        self.dir_lab.setText(str(self.v.out_dir or ""))
        self.t_tot.setText(fmt_time(eng.get_progress()[1]))
        self.t_cur.setText("00:00")
        self.seek.set_value(0.0)
        self.play.set_playing(False)

    def retranslate(self):
        self.retr()
        self.play.setToolTip(tr("tip_play"))
        self.stop_btn.setToolTip(tr("tip_stop"))
        self.master.setToolTip(tr("master"))
        for r in self.rows:
            r.update()

    # ---- state
    def refresh_states(self):
        tracks = self.v.engine.tracks
        any_solo = any(t["solo"] for t in tracks)
        for i, r in enumerate(self.rows):
            t = tracks[i]
            r.set_state(i == self.selected, t["solo"] if any_solo else not t["muted"])

    def select(self, i):
        if self.rows:
            self.selected = max(0, min(len(self.rows) - 1, i))
            self.refresh_states()
            self.scroll.ensureWidgetVisible(self.rows[self.selected])

    def toggle_mute(self, i):
        t = self.v.engine.tracks[i]
        t["muted"] = not t["muted"]
        self.refresh_states()

    def toggle_solo(self, i):
        t = self.v.engine.tracks[i]
        t["solo"] = not t["solo"]
        self.refresh_states()

    def _master(self, x):
        self.v.engine.master = x
        self.v.cfg["master"] = x

    # ---- transport
    def toggle_play(self):
        eng = self.v.engine
        try:
            if eng.playing:
                eng.pause()
            else:
                eng.play()
        except RuntimeError as exc:
            QMessageBox.warning(self, tr("err_title"), str(exc))
        self.play.set_playing(eng.playing)

    def stop(self):
        self.v.engine.stop()
        self.play.set_playing(False)

    def seek_ratio(self, r):
        self.v.engine.seek(r)
        self.tick()

    def tick(self):
        eng = self.v.engine
        if not self.rows:
            return
        cur, tot = eng.get_progress()
        ratio = cur / tot if tot else 0.0
        if not self.seek.drag:
            self.seek.set_value(ratio)
            self.t_cur.setText(fmt_time(cur))
        lv = eng.levels
        for i, r in enumerate(self.rows):
            r.wave.set_ratio(ratio)
            r.meter.set_level(lv[i] if i < len(lv) else 0.0)
        self.play.set_playing(eng.playing)


# =============================================================================
# SETTINGS page
# =============================================================================
class SettingsPage(QScrollArea, Tr):
    def __init__(self, v):
        super().__init__()
        self._init_tr()
        self.v = v
        self.setWidgetResizable(True)
        self.setFrameShape(QScrollArea.NoFrame)
        self.setHorizontalScrollBarPolicy(Qt.ScrollBarAlwaysOff)
        body = QWidget()
        self.setWidget(body)
        lay = QVBoxLayout(body)
        lay.setContentsMargins(32, 26, 38, 24)
        lay.setSpacing(0)

        t = self.T(mk_label("", 20, COL_TEXT, True), "set_title")
        apply_soft_text(t)
        lay.addWidget(t)
        lay.addSpacing(16)

        # --- interface
        c1 = self._section(lay, "set_ui")
        self.lang = Select(v, [("en", "English"), ("ru", "Русский")], v.cfg["lang"], 240)
        self.lang.changed.connect(v.on_lang)
        self._row(c1, "set_lang", self.lang)
        self.accent = AccentPicker(v)
        self.accent.changed.connect(v.on_accent)
        self._row(c1, "set_accent", self.accent)
        self.grain = CheckBox(v)
        self.grain.setChecked(bool(v.cfg.get("grain", True)))
        self.grain.toggled.connect(v.on_grain)
        self._row(c1, "set_grain", self.grain)
        self.notify = CheckBox(v)
        self.notify.setChecked(bool(v.cfg.get("notify", True)))
        self.notify.toggled.connect(v.on_notify)
        self._row(c1, "set_notify", self.notify)
        lay.addSpacing(12)

        # --- files
        c0 = self._section(lay, "set_files")
        self.save_mode = Select(v, [], v.cfg.get("out_mode", "track"), 300)
        self.save_mode.changed.connect(v.on_save_mode)
        self._row(c0, "set_save", self.save_mode)
        frow = QHBoxLayout()
        frow.addSpacing(250)
        self.pick_btn = ActionButton(v, "", "folder", filled=False)
        self.T(self.pick_btn, "btn_choose")
        self.pick_btn.clicked.connect(v.choose_out_folder)
        frow.addWidget(self.pick_btn)
        self.folder_lab = mk_label("", 9, COL_SUB, cls=ElidedLabel)
        frow.addWidget(self.folder_lab, 1)
        c0.addLayout(frow)
        lay.addSpacing(12)

        # --- audio
        c2 = self._section(lay, "set_audio")
        self.out = Select(v, [], v.cfg.get("out_dev", ""), 420)
        self.out.changed.connect(v.on_out_device)
        self._row(c2, "set_out", self.out)
        lay.addSpacing(12)

        # --- processing
        c3 = self._section(lay, "set_proc")
        self.dev = Select(v, [], v.cfg["device"], 300)
        self.dev.changed.connect(v.on_device)
        self._row(c3, "set_dev", self.dev)
        rl_row = QHBoxLayout()
        rl_lab = self.T(mk_label("", 10, COL_SUB), "set_rl")
        rl_lab.setFixedWidth(240)
        rl_row.addWidget(rl_lab)
        self.rl_bar = Bar(v, default=0.5)
        self.rl_bar.setFixedWidth(300)
        self.rl_bar.set_value(float(v.cfg.get("rl_strict", 0.5)))
        self.rl_bar.changed.connect(self._rl_changed)
        self.rl_bar.released.connect(lambda *_: save_cfg(self.v.cfg))
        rl_row.addWidget(self.rl_bar)
        self.rl_val = mk_label(f"{int(round(float(v.cfg.get('rl_strict', 0.5)) * 100))}%", 10, COL_SUB)
        rl_row.addWidget(self.rl_val)
        rl_row.addStretch(1)
        c3.addLayout(rl_row)
        self.rl_note_lab = self.T(mk_label("", 9, COL_DIM, wrap=True), "set_rl_d")
        c3.addWidget(self.rl_note_lab)
        self.gpu_lab = mk_label("", 9, COL_DIM)
        c3.addWidget(self.gpu_lab)
        self.log_lab = mk_label("", 9, COL_DIM, cls=ElidedLabel)
        c3.addWidget(self.log_lab)
        lay.addSpacing(12)

        # --- updates
        c_updates = self._section(lay, "set_updates")
        self.update_status = mk_label("", 9, COL_SUB, wrap=True)
        self.update_status.setWordWrap(True)
        self.update_status.setMinimumHeight(18)
        status_row = QHBoxLayout()
        status_row.addSpacing(250)
        status_row.addWidget(self.update_status, 1)
        c_updates.addLayout(status_row)
        self.update_btn = ActionButton(v, "", "check", filled=False)
        self.T(self.update_btn, "btn_check_updates")
        self.update_btn.clicked.connect(lambda: _start_update_check(self.v, manual=True))
        update_row = QHBoxLayout()
        update_row.addSpacing(250)
        update_row.addWidget(self.update_btn)
        update_row.addStretch(1)
        c_updates.addLayout(update_row)
        lay.addSpacing(12)

        # --- keys
        c4 = self._section(lay, "set_keys")
        self.key_labels = []
        for keys, key in (("Space", "k_space"), ("\u2190  /  \u2192", "k_seek"),
                          ("\u2191  /  \u2193   \u00b7   1 \u2013 9", "k_sel"), ("M  /  S", "k_ms"),
                          ("Home", "k_home"), ("Ctrl + O", "k_open"), ("Enter", "k_start"), ("Esc", "k_cancel")):
            row = QHBoxLayout()
            kl = mk_label(keys, 9.5, self.v.acc_l, True)
            kl.setFixedWidth(240)
            self.key_labels.append(kl)
            tl = self.T(mk_label("", 10, COL_SUB), key)
            row.addWidget(kl)
            row.addWidget(tl, 1)
            c4.addLayout(row)
        lay.addStretch(1)
        self.refresh()

    def _section(self, lay, key):
        card = Panel(self.v)
        cl = QVBoxLayout(card)
        cl.setContentsMargins(20, 14, 20, 14)
        cl.setSpacing(10)
        head = self.T(mk_label("", 11, COL_TEXT, True), key)
        cl.addWidget(head)
        lay.addWidget(card)
        return cl

    def _row(self, cl, key, widget):
        row = QHBoxLayout()
        lab = self.T(mk_label("", 10, COL_SUB), key)
        lab.setFixedWidth(240)
        row.addWidget(lab)
        row.addWidget(widget)
        row.addStretch(1)
        cl.addLayout(row)

    def refresh(self):
        cfg = self.v.cfg
        self.save_mode.set_items([("track", tr("save_track")), ("custom", tr("save_custom"))],
                                 cfg.get("out_mode", "track"))
        custom = cfg.get("out_mode") == "custom"
        self.pick_btn.setVisible(custom)
        self.folder_lab.setVisible(custom)
        self.folder_lab.setText(cfg.get("out_folder", ""))
        devs = [("", tr("out_default"))] + [(n, n) for n in list_output_devices()]
        self.out.set_items(devs, cfg.get("out_dev", ""))
        self.dev.set_items([("auto", tr("dev_auto")), ("cpu", tr("dev_cpu")), ("cuda", tr("dev_cuda"))],
                           cfg["device"])
        g = self.v.gpu_name
        self.gpu_lab.setText(tr("gpu_check") if g is None else (tr("gpu_found", name=g) if g else tr("gpu_none")))
        self.log_lab.setText(tr("log_path", path=log_path()))

    def _rl_changed(self, x):
        self.v.cfg["rl_strict"] = round(float(x), 2)
        self.rl_val.setText(f"{int(round(float(x) * 100))}%")

    def recolor(self):
        c = self.v.acc_l
        for kl in self.key_labels:
            kl.setStyleSheet(f"color: rgba({c.red()},{c.green()},{c.blue()},255); background: transparent;")

    def retranslate(self):
        self.retr()
        self.refresh()


# =============================================================================
# main window
# =============================================================================
class GrainOverlay(QWidget):
    """One film layer over the whole window: grain, micro scratches, dust, vignette."""

    def __init__(self, v):
        super().__init__(v)
        self.v = v
        self._pm, self._key = None, None
        self.setAttribute(Qt.WA_TransparentForMouseEvents, True)
        self.setAttribute(Qt.WA_NoSystemBackground, True)
        self._rt = QTimer(self)
        self._rt.setSingleShot(True)
        self._rt.timeout.connect(self._rebuild)

    def _cur_key(self):
        return (self.width(), self.height(), self.devicePixelRatioF())

    def _rebuild(self):
        self._pm = make_film_overlay(self.width(), self.height(), self.devicePixelRatioF())
        self._key = self._cur_key()
        self.update()

    def paintEvent(self, e):
        if not self.v.cfg.get("grain") or self.width() < 4:
            return
        if self._pm is None:
            self._rebuild()
        p = QPainter(self)
        if self._key == self._cur_key():
            p.drawPixmap(0, 0, self._pm)
        else:
            p.drawPixmap(self.rect(), self._pm)          # stretched until the debounced rebuild
            self._rt.start(160)


class MainWindow(QWidget):
    def __init__(self):
        super().__init__()
        self.cfg = load_cfg()
        set_lang(self.cfg["lang"])
        self.engine = Engine()
        self.engine.master = float(self.cfg.get("master", 1.0))
        self.engine.device_name = self.cfg.get("out_dev", "")
        self.worker: SplitWorker | None = None
        self.gpu_name = None            # None = still checking
        self.track_path: Path | None = None
        self.out_dir: Path | None = None
        self.busy = False
        self.tray = None
        self.after_action = "none"
        self._internal_drag = False
        self.alt = bool(self.cfg.get("alt", False))
        self.apply_out_root()
        self._set_accent(self.cfg["accent"])

        self.setWindowTitle(APP_NAME)
        scr = QApplication.primaryScreen().availableGeometry()
        self.resize(min(1120, scr.width() - 40), min(830, scr.height() - 40))
        self.setMinimumSize(820, 560)
        self.setAcceptDrops(True)
        self.apply_style()

        root = QHBoxLayout(self)
        root.setContentsMargins(0, 0, 0, 0)
        root.setSpacing(0)
        self.sidebar = Sidebar(self)
        root.addWidget(self.sidebar)
        self.stack = QStackedWidget()
        root.addWidget(self.stack, 1)
        self.split = SplitPage(self)
        self.mixer = MixerPage(self)
        self.settings = SettingsPage(self)
        for pg in (self.split, self.mixer, self.settings):
            self.stack.addWidget(pg)
        self.sidebar.navigate.connect(self.goto)
        self.sidebar.logo.pulse.connect(self.toggle_alt)
        self.split.progress.cancel.clicked.connect(self.cancel_split)

        self.overlay = GrainOverlay(self)
        self.overlay.setGeometry(self.rect())
        self.overlay.raise_()

        self.timer = QTimer(self)
        self.timer.setInterval(33)
        self.timer.timeout.connect(self.mixer.tick)
        self.timer.start()

        self.split.progress.recolor()
        self.settings.recolor()
        self._shortcuts()
        self.sidebar.set_enabled(1, False)
        self.goto(0)
        self.probe = GpuProbe()
        self.probe.result.connect(self.on_gpu)
        QTimer.singleShot(3000, self.probe.start)

    # ---- theme
    def _set_accent(self, hx):
        c = QColor(hx)
        if not c.isValid():
            c = QColor(DEFAULT_ACCENT)
        self.acc = c
        h = max(0.0, c.hslHueF())
        self.acc_l = QColor.fromHslF(h, min(1.0, c.hslSaturationF() * 0.95),
                                     min(0.86, c.lightnessF() + 0.22))
        self.cfg["accent"] = c.name()

    def surface(self, r=12, g=11, b=17, a=225):
        return QColor(0, 0, 0, 255) if self.alt else QColor(r, g, b, a)

    def border(self, a=30):
        return with_alpha(self.acc_l, min(255, a * 2.2)) if self.alt else QColor(210, 202, 226, a)

    def bg_main(self):
        return QColor(0, 0, 0) if self.alt else BG_MAIN

    def bg_side(self):
        return QColor(0, 0, 0) if self.alt else BG_SIDE

    def apply_style(self):
        a = self.acc_l
        rgb = f"{a.red()},{a.green()},{a.blue()}"
        mbg = "#000000" if self.alt else "#0e0d13"
        mbd = f"rgba({rgb},0.45)" if self.alt else "rgba(210,202,226,0.2)"
        self.setStyleSheet(f"""
            QToolTip {{ background: #14121c; color: #e6e1f0; border: 1px solid rgba(210,202,226,0.22);
                        padding: 4px 8px; font-family: "{FONT}"; font-size: 9pt; }}
            QMenu {{ background: {mbg}; border: 1px solid {mbd}; padding: 4px;
                     color: #e6e1f0; font-family: "{FONT}"; font-size: 10pt; }}
            QMenu::item {{ padding: 8px 20px 8px 8px; border-radius: 3px; }}
            QMenu::item:selected {{ background: rgba({rgb},0.26); }}
            QScrollArea {{ background: transparent; border: none; }}
            QScrollArea > QWidget > QWidget {{ background: transparent; }}
            QScrollBar:vertical {{ background: transparent; width: 10px; margin: 2px; }}
            QScrollBar::handle:vertical {{ background: rgba(210,202,226,0.18); border-radius: 3px; min-height: 28px; }}
            QScrollBar::handle:vertical:hover {{ background: rgba({rgb},0.55); }}
            QScrollBar::add-line:vertical, QScrollBar::sub-line:vertical {{ height: 0; }}
            QScrollBar::add-page:vertical, QScrollBar::sub-page:vertical {{ background: none; }}
        """)

    def paintEvent(self, e):
        p = QPainter(self)
        p.fillRect(self.rect(), self.bg_main())

    def resizeEvent(self, e):
        if not hasattr(self, "overlay"):
            return
        self.sidebar.set_compact(self.width() < 940)
        self.overlay.setGeometry(self.rect())
        self.overlay.raise_()

    def refresh_all(self):
        for w in self.findChildren(QWidget):
            w.update()
        self.update()

    # ---- navigation
    def goto(self, i):
        if i == 1 and not self.engine.tracks:
            i = 0
        self.stack.setCurrentIndex(i)
        self.sidebar.set_current(i)
        self.overlay.raise_()

    def _shortcuts(self):
        def sc(seq, fn):
            s = QShortcut(QKeySequence(seq), self)
            s.activated.connect(lambda: fn() if self.stack.currentWidget() is self.mixer and self.mixer.rows else None)
            return s

        m = self.mixer
        self._sc = [
            sc("Space", m.toggle_play),
            sc("Left", lambda: self.engine.seek_seconds(-5)),
            sc("Right", lambda: self.engine.seek_seconds(5)),
            sc("Home", lambda: self.engine.seek(0.0)),
            sc("Up", lambda: m.select(m.selected - 1)),
            sc("Down", lambda: m.select(m.selected + 1)),
            sc("M", lambda: m.toggle_mute(m.selected)),
            sc("S", lambda: m.toggle_solo(m.selected)),
        ]
        for n in range(1, 10):
            self._sc.append(sc(str(n), lambda n=n: m.select(n - 1)))

        def extra(seq, fn):
            s = QShortcut(QKeySequence(seq), self)
            s.activated.connect(fn)
            self._sc.append(s)

        extra("Ctrl+O", self.shortcut_open)
        extra("Return", self.shortcut_start)
        extra("Enter", self.shortcut_start)
        extra("Escape", self.shortcut_cancel)

    def shortcut_open(self):
        if not self.busy:
            self.goto(0)
            self.split.show_upload()
            self.split.upload.browse()

    def shortcut_start(self):
        up = self.split.upload
        if (not self.busy and self.stack.currentWidget() is self.split and up.path
                and self.split.stack.currentIndex() == 0):
            self.start_split(up.path)

    def shortcut_cancel(self):
        if self.busy:
            self.cancel_split()

    # ---- drag & drop anywhere on the window
    def dragEnterEvent(self, e):
        if self._internal_drag:
            e.ignore()
            return
        if e.mimeData().hasUrls() and not self.busy:
            e.acceptProposedAction()

    def dropEvent(self, e):
        if self._internal_drag or self.busy:
            e.ignore()
            return
        for u in e.mimeData().urls():
            pth = Path(u.toLocalFile())
            if pth.is_file():
                self.goto(0)
                self.split.show_upload()
                self.split.upload.set_file(pth)
                break

    # ---- processing
    def start_split(self, path, force=False):
        if self.busy:
            return
        if not path or not Path(path).exists():
            QMessageBox.warning(self, tr("err_title"), tr("err_nofile"))
            return
        ensure_ffmpeg_on_path()
        self.engine.stop()
        self.track_path = Path(path)
        mode = self.cfg["mode"]
        self.out_dir = out_dir_for(self.track_path, mode)
        device = self.cfg["device"]
        if device == "cuda" and self.gpu_name == "":
            device = "auto"
        self.busy = True
        self.split.progress.begin(self.track_path.name)
        self.split.show_progress()
        self.goto(0)
        self.worker = SplitWorker(self.engine, self.track_path, mode, device, force)
        self.worker.rl_strict = float(self.cfg.get("rl_strict", 0.5))
        self.worker.progress.connect(self.on_progress)
        self.worker.info.connect(self.split.progress.set_info)
        self.worker.done.connect(self.on_done)
        self.worker.failed.connect(self.on_failed)
        self.worker.cancelled.connect(self.on_cancelled)
        self.worker.start()

    def device_kind(self):
        """'cuda' / 'cpu' as the separation will really run; None while the GPU is still being probed."""
        d = self.cfg.get("device", "auto")
        if d in ("cpu", "cuda"):
            return "cpu" if (d == "cuda" and self.gpu_name == "") else d
        if self.gpu_name is None:
            return None
        return "cuda" if self.gpu_name else "cpu"

    def save_speed(self):
        sp = getattr(self.worker, "speed", None)
        if not sp:
            return
        dev, k = sp
        cur = self.cfg.setdefault("speed", {})
        old = cur.get(dev)
        cur[dev] = round(k if not old else 0.5 * old + 0.5 * k, 6)
        save_cfg(self.cfg)
        self.split.upload.refresh()

    def run_after_action(self):
        act = getattr(self, "after_action", "none")
        self.after_action = "none"
        if act not in ("sleep", "off") or os.name != "nt":
            return
        left = [60]
        box = QMessageBox(QMessageBox.Information, APP_NAME, tr("after_d_" + act, s=left[0]),
                          QMessageBox.NoButton, self)
        box.addButton(tr("after_cancel"), QMessageBox.RejectRole)
        box.setAttribute(Qt.WA_DeleteOnClose)
        tm = QTimer(box)

        def tick():
            left[0] -= 1
            if left[0] <= 0:
                tm.stop()
                box.close()
                run_system_action(act)
            else:
                box.setText(tr("after_d_" + act, s=left[0]))

        tm.timeout.connect(tick)
        box.finished.connect(lambda *_: tm.stop())     # any close without the timeout = cancelled
        self._after_box = box
        tm.start(1000)
        box.open()

    def cancel_split(self):
        if self.worker:
            self.worker.cancel()
            self.split.progress.set_cancelling()

    def on_progress(self, frac, stage, eta, pct):
        self.split.progress.update_progress(frac, stage, eta, pct)

    def on_done(self, files):
        self.busy = False
        self.split.progress.update_progress(1.0, "load", -1.0, -1)
        self.mixer.rebuild()
        self.sidebar.set_enabled(1, True)
        self.split.show_upload()
        self.notify_done(len(files))
        self.save_speed()
        QTimer.singleShot(280, lambda: self.goto(1))
        self.run_after_action()
        if getattr(self.worker, "rl_mono", False):
            QMessageBox.information(self, APP_NAME, tr("rl_mono_warn"))

    def on_failed(self, msg):
        self.busy = False
        self.split.show_upload()
        QMessageBox.critical(self, tr("err_proc"), msg)

    def on_cancelled(self):
        self.busy = False
        self.split.show_upload()

    def open_output_folder(self):
        d = self.out_dir
        if d and Path(d).exists():
            if os.name == "nt":
                os.startfile(str(d))
            elif sys.platform == "darwin":
                subprocess.run(["open", str(d)])
            else:
                subprocess.run(["xdg-open", str(d)])

    # ---- settings callbacks
    def on_lang(self, code):
        self.cfg["lang"] = code
        set_lang(code)
        self.retranslate()

    def on_accent(self, hx):
        self._set_accent(hx)
        self.apply_style()
        self.split.progress.recolor()
        self.settings.recolor()
        self.refresh_all()

    def on_grain(self, on):
        self.cfg["grain"] = bool(on)
        self.refresh_all()

    def on_notify(self, on):
        self.cfg["notify"] = bool(on)

    def toggle_alt(self):
        self.alt = not self.alt
        self.cfg["alt"] = self.alt
        self.apply_style()
        self.refresh_all()

    def bring_front(self):
        self.showNormal()
        self.raise_()
        self.activateWindow()

    def notify_done(self, n):
        if not self.cfg.get("notify", True):
            return
        title = tr("notif_title")
        body = tr("notif_body", name=self.track_path.name if self.track_path else "", n=n)
        try:
            if QSystemTrayIcon.isSystemTrayAvailable():
                if self.tray is None:
                    self.tray = QSystemTrayIcon(self.windowIcon(), self)
                    self.tray.messageClicked.connect(self.bring_front)
                self.tray.show()
                self.tray.showMessage(title, body, self.windowIcon(), 6000)
                QTimer.singleShot(12000, self.tray.hide)
        except Exception:
            pass
        QApplication.alert(self, 0)

    def on_out_device(self, name):
        self.cfg["out_dev"] = name or ""
        self.engine.set_device(name)

    def on_device(self, val):
        self.cfg["device"] = val
        self.split.upload.refresh()

    def apply_out_root(self):
        global OUT_ROOT
        f = self.cfg.get("out_folder", "")
        OUT_ROOT = Path(f) if (self.cfg.get("out_mode") == "custom" and f) else None

    def choose_out_folder(self):
        start = self.cfg.get("out_folder") or self.cfg.get("last_dir", "")
        d = QFileDialog.getExistingDirectory(self, tr("pick_folder"), start)
        if d:
            self.cfg["out_folder"] = d
            self.cfg["out_mode"] = "custom"
            self.apply_out_root()
            self.settings.refresh()
            self.split.upload.refresh()
        return bool(d)

    def on_save_mode(self, val):
        self.cfg["out_mode"] = val
        if val == "custom" and not self.cfg.get("out_folder"):
            if not self.choose_out_folder():
                self.cfg["out_mode"] = "track"
        self.apply_out_root()
        self.settings.refresh()
        self.split.upload.refresh()
        self.apply_out_root()
        self.settings.refresh()
        self.split.upload.refresh()

    def on_gpu(self, name):
        self.gpu_name = name
        self.settings.refresh()
        self.split.upload.refresh()

    def retranslate(self):
        self.setWindowTitle(APP_NAME)
        self.sidebar.retranslate()
        self.split.retranslate()
        self.mixer.retranslate()
        self.settings.retranslate()
        self.refresh_all()

    # ---- close
    def closeEvent(self, e):
        save_cfg(self.cfg)
        if self.worker and self.busy:
            self.worker.cancel()
            if self.worker.thread:
                self.worker.thread.join(2.0)
        self.engine.playing = False
        self.engine.close_stream()
        super().closeEvent(e)



# =============================================================================
# GitHub auto-updater (portable / one-file Windows build)
# =============================================================================
GITHUB_REPO = "phrq727/PhSplitter"
GITHUB_LATEST_API = f"https://api.github.com/repos/{GITHUB_REPO}/releases/latest"
UPDATE_ASSET_NAME = "PhSplitter.exe"


class UpdateSignals(QObject):
    finished = Signal(object)


def _version_tuple(value: str):
    '''Convert tags such as v1.4 or 1.4.1 into comparable numeric tuples.'''
    nums = re.findall(r"\d+", str(value))
    return tuple(int(x) for x in nums) if nums else (0,)


def _check_github_update():
    '''Runs in a background thread. Returns release metadata or None.'''
    if not getattr(sys, "frozen", False) or os.name != "nt":
        return None
    req = urllib.request.Request(
        GITHUB_LATEST_API,
        headers={"Accept": "application/vnd.github+json", "User-Agent": f"{APP_NAME}-updater"},
    )
    with urllib.request.urlopen(req, timeout=8) as response:
        release = json.loads(response.read().decode("utf-8"))
    latest_tag = str(release.get("tag_name", "")).strip()
    if not latest_tag or _version_tuple(latest_tag) <= _version_tuple(APP_VER):
        return None
    asset = next((a for a in release.get("assets", [])
                  if a.get("name", "").lower() == UPDATE_ASSET_NAME.lower()), None)
    if not asset or not asset.get("browser_download_url"):
        return {"error": f"В релизе {latest_tag} не найден файл {UPDATE_ASSET_NAME}."}
    return {
        "version": latest_tag,
        "url": asset["browser_download_url"],
        "digest": asset.get("digest") or "",
        "size": int(asset.get("size") or 0),
        "notes": str(release.get("body") or ""),
        "html_url": release.get("html_url", f"https://github.com/{GITHUB_REPO}/releases/latest"),
    }


import http.client
from PySide6.QtWidgets import QDialog, QProgressBar, QPushButton


class _UpdateCancelled(Exception):
    pass


def _can_write(folder: Path) -> bool:
    try:
        with tempfile.NamedTemporaryFile(dir=str(folder), prefix=".phs_", delete=True):
            pass
        return True
    except Exception:
        return False


def _download_update(info: dict, destination: Path, on_progress=None, cancel=None):
    """Download with progress, resume after a network drop, MZ + SHA-256 check.
    Data goes to '<name>.<version>.part' first and is renamed to `destination` when complete."""
    import hashlib
    ver = re.sub(r"[^0-9A-Za-z._-]", "_", str(info.get("version", "x")))
    part = destination.with_name(f"{destination.stem}.{ver}.part")
    for old in destination.parent.glob(f"{destination.stem}.*.part"):      # leftovers of other versions
        if old != part:
            try:
                old.unlink()
            except Exception:
                pass
    headers = {"User-Agent": f"{APP_NAME}-updater"}
    total = int(info.get("size") or 0)
    done = part.stat().st_size if part.exists() else 0
    if total and done > total:
        part.unlink()
        done = 0
    stalled, last = 0, None
    while not (total and done >= total):
        if cancel is not None and cancel.is_set():
            raise _UpdateCancelled()
        before = done
        h = dict(headers)
        if done:
            h["Range"] = f"bytes={done}-"
        try:
            with urllib.request.urlopen(urllib.request.Request(info["url"], headers=h), timeout=20) as r:
                if done and getattr(r, "status", 200) != 206:              # server ignored Range -> start over
                    done = 0
                length = int(r.headers.get("Content-Length") or 0)
                if not total and length:
                    total = done + length
                with part.open("ab" if done else "wb") as out:
                    while True:
                        if cancel is not None and cancel.is_set():
                            raise _UpdateCancelled()
                        chunk = r.read(256 * 1024)
                        if not chunk:
                            break
                        out.write(chunk)
                        done += len(chunk)
                        if on_progress:
                            on_progress(done, total)
            if not total:                                                  # unknown size: stream ended = finished
                break
        except _UpdateCancelled:
            raise
        except (urllib.error.URLError, OSError, http.client.HTTPException) as exc:
            last = exc
            if isinstance(exc, urllib.error.HTTPError) and exc.code in (401, 403, 404, 410):
                raise
        if done == before:
            stalled += 1
            if stalled > 4:
                raise RuntimeError(f"Не удалось скачать файл: {last or 'соединение прервано'}")
            for _ in range(stalled * 2):                                   # pause before the retry
                if cancel is not None and cancel.is_set():
                    raise _UpdateCancelled()
                time.sleep(0.5)
        else:
            stalled = 0
        done = part.stat().st_size if part.exists() else 0                 # the file on disk is the truth

    if on_progress and total:
        on_progress(total, total)
    # A Windows executable must begin with the DOS MZ signature.
    with part.open("rb") as f:
        if f.read(2) != b"MZ":
            part.unlink(missing_ok=True)
            raise RuntimeError("GitHub вернул файл, который не похож на Windows EXE.")
    expected = str(info.get("digest", ""))
    if expected.startswith("sha256:"):
        hasher = hashlib.sha256()
        with part.open("rb") as f:
            for chunk in iter(lambda: f.read(1024 * 1024), b""):
                if cancel is not None and cancel.is_set():
                    raise _UpdateCancelled()
                hasher.update(chunk)
        if hasher.hexdigest().lower() != expected.split(":", 1)[1].lower():
            part.unlink(missing_ok=True)
            raise RuntimeError("SHA-256 скачанного файла не совпадает с опубликованным GitHub.")
    os.replace(part, destination)


def _launch_replacement(exe_path: Path, new_exe: Path):
    """Hidden detached batch file:
       * makes a backup (.old), then retries `move` until the old exe is really released
         (a one-file exe has a parent process that outlives us - that was the 'file is in use' error);
       * starts the new exe with a clean PyInstaller environment (otherwise it tries to reuse our
         already deleted _MEI folder - that was 'Failed to load Python DLL');
       * waits for the new build to confirm it works; if it dies, rolls back to the backup."""
    pid = os.getpid()
    tmp = Path(tempfile.gettempdir())
    backup = exe_path.with_suffix(exe_path.suffix + ".old")
    okfile = tmp / f"PhSplitter_update_ok_{pid}.flag"
    bat = tmp / f"PhSplitter_update_{pid}.bat"

    def q(p):                                   # path for a batch `set "X=..."` line
        return str(p).replace("%", "%%")

    script = f"""@echo off
chcp 65001 >NUL
setlocal EnableExtensions
set "PYINSTALLER_RESET_ENVIRONMENT=1"
set "_MEIPASS2="
set "TARGET={q(exe_path)}"
set "NEWFILE={q(new_exe)}"
set "BACKUP={q(backup)}"
set "OKFILE={q(okfile)}"
set "EXENAME={q(exe_path.name)}"
set /a TRIES=0

copy /Y "%TARGET%" "%BACKUP%" >NUL 2>NUL
if errorlevel 1 goto failed

:swap
set /a TRIES+=1
move /Y "%NEWFILE%" "%TARGET%" >NUL 2>NUL
if not exist "%NEWFILE%" goto placed
if %TRIES% GEQ 90 goto failed
ping -n 2 127.0.0.1 >NUL
goto swap

:placed
ping -n 3 127.0.0.1 >NUL
del /F /Q "%OKFILE%" >NUL 2>NUL
set "PHSPLITTER_UPDATE_OK=%OKFILE%"
start "" "%TARGET%"
set "PHSPLITTER_UPDATE_OK="
set /a WAIT=0

:waitok
if exist "%OKFILE%" goto success
set /a WAIT+=1
if %WAIT% GEQ 6 (
    tasklist /FI "IMAGENAME eq %EXENAME%" /NH 2>NUL | find /I "%EXENAME%" >NUL
    if errorlevel 1 goto rollback
)
if %WAIT% GEQ 120 goto end
ping -n 2 127.0.0.1 >NUL
goto waitok

:success
del /F /Q "%OKFILE%" >NUL 2>NUL
del /F /Q "%BACKUP%" >NUL 2>NUL
goto end

:rollback
set /a RB=0
:rbloop
set /a RB+=1
copy /Y "%BACKUP%" "%TARGET%" >NUL 2>NUL
if not errorlevel 1 goto rbdone
if %RB% GEQ 15 goto end
ping -n 2 127.0.0.1 >NUL
goto rbloop
:rbdone
del /F /Q "%BACKUP%" >NUL 2>NUL
start "" "%TARGET%"
goto end

:failed
del /F /Q "%NEWFILE%" >NUL 2>NUL
start "" "%TARGET%"

:end
(goto) 2>NUL & del /F /Q "%~f0" >NUL 2>NUL
"""
    bat.write_text(script, encoding="utf-8")        # utf-8 + chcp 65001: paths with unusual characters survive
    env = os.environ.copy()
    env.pop("_MEIPASS2", None)
    env["PYINSTALLER_RESET_ENVIRONMENT"] = "1"
    flags = 0x08000000 | 0x00000200                 # CREATE_NO_WINDOW | CREATE_NEW_PROCESS_GROUP
    subprocess.Popen(["cmd.exe", "/c", str(bat)], cwd=str(tmp), env=env, close_fds=True,
                     stdin=subprocess.DEVNULL, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                     creationflags=flags)


class _DlSignals(QObject):
    progress = Signal(object, object)
    finished = Signal(str)                          # "" = ok, "cancel", otherwise an error text


def _fmt_mb(n) -> str:
    return f"{n / 1048576:.1f}"


class UpdateProgressDialog(QDialog):
    """Modal window with a progress bar: percent, MB, speed, ETA, Cancel."""

    def __init__(self, parent, info: dict, new_exe: Path):
        super().__init__(parent)
        self.ok = False
        self._info, self._new_exe = info, new_exe
        self._cancel = threading.Event()
        self._samples = deque(maxlen=40)
        self._last_emit = 0.0
        acc = parent.acc.name() if hasattr(parent, "acc") else DEFAULT_ACCENT
        self.setWindowTitle(APP_NAME)
        self.setModal(True)
        self.setFixedSize(460, 170)
        self.setWindowFlag(Qt.WindowContextHelpButtonHint, False)
        self.setStyleSheet(f"""
            QDialog {{ background: {BG_MAIN.name()}; }}
            QLabel {{ color: {COL_TEXT.name()}; background: transparent; }}
            QProgressBar {{ background: #15131c; border: 1px solid #2c2838; border-radius: 4px; }}
            QProgressBar::chunk {{ background: {acc}; border-radius: 3px; }}
            QPushButton {{ color: {COL_TEXT.name()}; background: #15131c; border: 1px solid #3a3450;
                           border-radius: 4px; padding: 6px 18px; }}
            QPushButton:hover {{ border-color: {acc}; }}
            QPushButton:disabled {{ color: {COL_DIM.name()}; }}
        """)
        lay = QVBoxLayout(self)
        lay.setContentsMargins(22, 20, 22, 16)
        lay.setSpacing(10)
        self.title = QLabel(f"Скачивание обновления {info['version']}…")
        self.title.setFont(QFont(FONT, 11))
        self.detail = QLabel("Подключение…")
        self.detail.setStyleSheet(f"color: {COL_SUB.name()}; background: transparent;")
        self.bar = QProgressBar()
        self.bar.setRange(0, 1000)
        self.bar.setTextVisible(False)
        self.bar.setFixedHeight(12)
        self.btn = QPushButton("Отмена")
        self.btn.clicked.connect(self.reject)
        row = QHBoxLayout()
        row.addStretch(1)
        row.addWidget(self.btn)
        lay.addWidget(self.title)
        lay.addWidget(self.bar)
        lay.addWidget(self.detail)
        lay.addStretch(1)
        lay.addLayout(row)

        self.sig = _DlSignals(self)
        self.sig.progress.connect(self._on_progress)
        self.sig.finished.connect(self._finished)
        threading.Thread(target=self._work, daemon=True).start()

    # --- worker thread
    def _work(self):
        try:
            _download_update(self._info, self._new_exe, self._emit_progress, self._cancel)
            self.sig.finished.emit("")
        except _UpdateCancelled:
            self.sig.finished.emit("cancel")
        except Exception as exc:
            self.sig.finished.emit(str(exc) or exc.__class__.__name__)

    def _emit_progress(self, done, total):
        now = time.monotonic()
        if now - self._last_emit >= 0.1 or (total and done >= total):
            self._last_emit = now
            self.sig.progress.emit(done, total)

    # --- UI thread
    def _on_progress(self, done, total):
        now = time.monotonic()
        self._samples.append((now, done))
        t0, d0 = self._samples[0]
        speed = (done - d0) / (now - t0) if now - t0 > 0.5 else 0.0
        ver = self._info["version"]
        if total:
            self.bar.setRange(0, 1000)
            self.bar.setValue(int(done * 1000 / total))
            if done >= total:
                self.title.setText("Проверка файла…")
                self.detail.setText("")
                return
            eta = ""
            if speed > 1024:
                m, s = divmod(int((total - done) / speed), 60)
                eta = f" · осталось {m}:{s:02d}"
            spd = f" · {_fmt_mb(speed)} МБ/с" if speed > 0 else ""
            self.title.setText(f"Скачивание обновления {ver} - {done * 100 / total:.0f}%")
            self.detail.setText(f"{_fmt_mb(done)} / {_fmt_mb(total)} МБ{spd}{eta}")
        else:
            self.bar.setRange(0, 0)                      # unknown size: busy animation
            self.detail.setText(f"{_fmt_mb(done)} МБ" + (f" · {_fmt_mb(speed)} МБ/с" if speed > 0 else ""))

    def _finished(self, err: str):
        if err == "":
            self.ok = True
            self.accept()
            return
        if err == "cancel":
            for p in self._new_exe.parent.glob(f"{self._new_exe.stem}.*.part"):
                try:
                    p.unlink()
                except Exception:
                    pass
        else:
            QMessageBox.warning(self, APP_NAME,
                                f"Не удалось скачать обновление:\n{err}\n\n"
                                "Скачанная часть сохранена - при повторной попытке загрузка продолжится.")
        QDialog.reject(self)

    def reject(self):                                    # Cancel button / Esc / close
        if not self._cancel.is_set():
            self._cancel.set()
            self.btn.setEnabled(False)
            self.title.setText("Отмена…")


def _begin_update(parent, info: dict):
    exe_path = Path(sys.executable).resolve()
    if not exe_path.is_file():
        QMessageBox.warning(parent, APP_NAME, "Не удалось определить путь к EXE.")
        return
    if getattr(parent, "busy", False):
        QMessageBox.information(parent, APP_NAME,
                                "Сейчас идёт разделение трека. Дождитесь окончания и повторите обновление.")
        return
    if not _can_write(exe_path.parent):
        QMessageBox.warning(parent, APP_NAME,
                            f"Нет прав на запись в папку:\n{exe_path.parent}\n\n"
                            "Переместите PhSplitter.exe в другую папку (например, на рабочий стол) "
                            "или запустите программу от имени администратора.")
        return
    new_exe = exe_path.with_name(f"{exe_path.stem}.update.exe")
    dlg = UpdateProgressDialog(parent, info, new_exe)
    dlg.exec()
    if not dlg.ok:
        return
    try:
        _launch_replacement(exe_path, new_exe)
    except Exception as exc:
        try:
            new_exe.unlink(missing_ok=True)
        except Exception:
            pass
        QMessageBox.warning(parent, APP_NAME, f"Не удалось установить обновление:\n{exc}")
        return
    save_cfg(parent.cfg)
    QApplication.quit()


def _offer_update(parent, info, manual=False):
    settings = getattr(parent, "settings", None)
    button = getattr(settings, "update_btn", None)
    status = getattr(settings, "update_status", None)
    if button is not None:
        button.setEnabled(True)
        button.setText(tr("btn_check_updates"))

    def show_status(message, color=COL_SUB):
        if status is not None:
            status.setText(message)
            status.setStyleSheet(f"color: {color.name()}; background: transparent;")

    if info is None:
        if manual:
            show_status(tr("update_current", version=APP_VER), COL_SUB)
        return
    if info.get("status") == "not_frozen":
        if manual:
            show_status(tr("update_not_exe"), COL_DIM)
        return
    if info.get("error"):
        if manual:
            show_status(tr("update_check_error", error=info["error"]), COL_MUTE)
        return

    show_status(tr("update_available", version=info["version"], current=APP_VER), parent.acc_l)
    if not manual and parent.cfg.get("skip_version") == info["version"]:
        return
    box = QMessageBox(parent)
    box.setWindowTitle(APP_NAME)
    box.setIcon(QMessageBox.Question)
    box.setText(f"Доступна новая версия PhSplitter: {info['version']} (установлена {APP_VER}).\n\n"
                "Скачать и установить обновление сейчас?")
    notes = (info.get("notes") or "").strip()
    if notes:
        box.setDetailedText(notes[:2000])               # "Show Details..." = what's new
    b_yes = box.addButton("Обновить", QMessageBox.AcceptRole)
    b_later = box.addButton("Позже", QMessageBox.RejectRole)
    b_skip = box.addButton("Пропустить версию", QMessageBox.DestructiveRole)
    box.setDefaultButton(b_yes)
    box.setEscapeButton(b_later)
    box.exec()
    clicked = box.clickedButton()
    if clicked is b_yes:
        _begin_update(parent, info)
    elif clicked is b_skip:
        parent.cfg["skip_version"] = info["version"]
        save_cfg(parent.cfg)


def _start_update_check(parent, manual=False):
    # Network requests must not freeze the interface during startup.
    button = getattr(getattr(parent, "settings", None), "update_btn", None)
    if manual and button is not None:
        if not button.isEnabled():
            return
        button.setEnabled(False)
        button.setText(tr("update_checking"))
        status = getattr(getattr(parent, "settings", None), "update_status", None)
        if status is not None:
            status.setText(tr("update_checking"))
            status.setStyleSheet(f"color: {COL_SUB.name()}; background: transparent;")

    signals = UpdateSignals(parent)
    parent._update_signals = signals
    signals.finished.connect(lambda result: _offer_update(parent, result, manual=manual))

    def run():
        try:
            result = _check_github_update()
            if manual and not getattr(sys, "frozen", False):
                result = {"status": "not_frozen"}
        except Exception as exc:
            result = {"error": str(exc)} if manual else None
        signals.finished.emit(result)

    parent._update_thread = threading.Thread(target=run, daemon=True)
    parent._update_thread.start()

def main():
    if os.name == "nt":
        try:
            import ctypes
            ctypes.windll.shell32.SetCurrentProcessExplicitAppUserModelID(f"{APP_NAME}.App")
        except Exception:
            pass
    app = QApplication(sys.argv)
    app.setApplicationName(APP_NAME)
    load_app_font()
    app.setFont(QFont(FONT, 10))
    ico = resource_path("assets/icon.ico")
    if not ico.exists():
        ico = resource_path("assets/icon.png")
    app.setWindowIcon(QIcon(str(ico)))
    threading.Thread(target=list_output_devices, daemon=True).start()     # warm up while the UI is built
    win = MainWindow()
    win.setWindowIcon(QIcon(str(ico)))
    win.show()
    try:                                  # PyInstaller --splash (optional): hide the splash once the window is up
        import pyi_splash
        pyi_splash.close()
    except Exception:
        pass
    os.environ.pop("PYINSTALLER_RESET_ENVIRONMENT", None)
    _ok_flag = os.environ.pop("PHSPLITTER_UPDATE_OK", "")
    if _ok_flag:                          # started by the updater: confirm that the new build really works
        def _confirm_update_ok():
            try:
                Path(_ok_flag).write_text("ok")
            except Exception:
                pass
        QTimer.singleShot(2500, _confirm_update_ok)
    QTimer.singleShot(8000, lambda: _start_update_check(win))
    sys.exit(app.exec())


if __name__ == "__main__":
    import multiprocessing
    multiprocessing.freeze_support()     # frozen exe: never re-open a second window from a child process
    main()
