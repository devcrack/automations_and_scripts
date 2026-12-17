#!/usr/bin/env python3
# -*- coding: utf-8 -*-
"""
jellyfin_renamer.py
===================

Renombra películas, episodios, subtítulos y audio externo siguiendo la
convención de nombres de Jellyfin (compatible con Plex / Kodi).

PRERREQUISITO: las carpetas contenedoras YA deben estar bien nombradas.

    Peliculas/Interstellar (2014)/my_movie.mkv
        -> Peliculas/Interstellar (2014)/Interstellar (2014).mkv

    Series/Breaking Bad (2008) [tvdbid-81189]/S01/Breaking Bad file_01.mkv
        -> Series/Breaking Bad (2008) [tvdbid-81189]/S01/Breaking Bad (2008) S01E01.mkv

Modos:
    (por defecto)   Vista previa. NO toca ningún archivo.
    --apply         Renombra (pide confirmación salvo que uses --yes).
    --undo [LOG]    Deshace una ejecución (la última si no indicas LOG).
                    También es vista previa salvo que añadas --apply.
    --list-logs     Muestra el historial de ejecuciones.

Ejemplos:
    python3 jellyfin_renamer.py /media/WD/Peliculas
    python3 jellyfin_renamer.py /media/WD/Series --apply
    python3 jellyfin_renamer.py "/media/WD/Series/Dark (2017)/S01" --sequential
    python3 jellyfin_renamer.py --undo
    python3 jellyfin_renamer.py --undo --apply

Requiere Python 3.8+ y solo usa la librería estándar.
"""
from __future__ import annotations

import argparse
import json
import math
import os
import re
import sys
import unicodedata
import uuid
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Dict, Iterable, List, Optional, Set, Tuple

# ════════════════════════════════════════════════════════════════════════════
#  Configuración
# ════════════════════════════════════════════════════════════════════════════

VIDEO_EXT = {".mkv", ".mp4", ".m4v", ".avi", ".mov", ".wmv", ".ts", ".m2ts",
             ".webm", ".mpg", ".mpeg", ".flv", ".ogv", ".3gp", ".iso"}
SUB_EXT = {".srt", ".ass", ".ssa", ".vtt", ".sub", ".idx", ".sup", ".smi"}
# Audio externo (pistas sueltas). Se excluyen mp3/flac a propósito: en una
# carpeta de película suelen ser bandas sonoras, no pistas de doblaje.
AUDIO_EXT = {".mka", ".ac3", ".eac3", ".dts", ".aac"}
MEDIA_EXT = VIDEO_EXT | SUB_EXT | AUDIO_EXT

# Carpetas de extras que Jellyfin reconoce: no se entra en ellas.
EXTRA_DIRS = {"trailers", "extras", "featurettes", "behind the scenes",
              "deleted scenes", "interviews", "scenes", "samples", "sample",
              "shorts", "other", "clips", "backdrops", "theme-music"}

LOG_DIR = Path(os.environ.get("JELLYFIN_RENAMER_HOME",
                              str(Path.home() / ".jellyfin_renamer"))) / "logs"
TMP_PREFIX = ".jfr-tmp-"

# ════════════════════════════════════════════════════════════════════════════
#  Utilidades de texto
# ════════════════════════════════════════════════════════════════════════════


def nfc(s: str) -> str:
    """macOS entrega nombres en NFD ('n' + '~'); se normaliza a NFC ('ñ')."""
    return unicodedata.normalize("NFC", s)


def fold(s: str) -> str:
    """Minúsculas y sin acentos. SOLO para buscar/comparar, nunca para nombrar."""
    s = unicodedata.normalize("NFKD", s)
    return "".join(c for c in s if not unicodedata.combining(c)).lower()


def natural_key(value) -> list:
    """Orden natural: 'ep2' < 'ep10' (el orden alfabético daría lo contrario)."""
    s = value.name if isinstance(value, Path) else str(value)
    return [int(t) if t.isdigit() else t.lower() for t in re.split(r"(\d+)", s)]


def path_key(p: Path) -> str:
    """Clave para detectar colisiones también en sistemas case-insensitive (macOS)."""
    return nfc(str(p)).casefold()


# ════════════════════════════════════════════════════════════════════════════
#  Títulos y carpetas
# ════════════════════════════════════════════════════════════════════════════

# Etiquetas entre [] o {}: [tvdbid-81189], {tmdb-157336}, [imdbid-tt0816692]...
TAG_RE = re.compile(r"\s*[\[\{][^\]\}]*[\]\}]")
# "Nombre (Año)" -> se queda solo hasta el año, ignorando lo que venga después.
TITLE_RE = re.compile(r"^\s*(?P<name>.+?)\s*\(\s*(?P<year>(?:18|19|20)\d{2})\s*\)")
SEASON_DIR_RE = re.compile(r"^(?:season|temporada|series|s)[\s._-]*(\d{1,3})$", re.I)
SPECIALS_DIR_RE = re.compile(r"^(?:specials?|especiales?)$", re.I)


def clean_title(folder_name: str) -> Tuple[str, str, Optional[str]]:
    """
    'Breaking Bad (2008) [tvdbid-81189]' -> ('Breaking Bad (2008)', 'Breaking Bad', '2008')
    'Breaking Bad [tvdbid-81189]'        -> ('Breaking Bad', 'Breaking Bad', None)
    """
    raw = TAG_RE.sub("", nfc(folder_name))
    m = TITLE_RE.match(raw)
    if m:
        name = re.sub(r"\s+", " ", m.group("name")).strip()
        return f"{name} ({m.group('year')})", name, m.group("year")
    name = re.sub(r"\s+", " ", raw).strip()
    return name, name, None


def season_number(dirname: str) -> Optional[int]:
    """'Season 01' / 'S01' / 'Temporada 1' -> 1 ; 'Specials' / 'S00' -> 0."""
    if SPECIALS_DIR_RE.match(dirname.strip()):
        return 0
    m = SEASON_DIR_RE.match(dirname.strip())
    return int(m.group(1)) if m else None


def title_pattern(name: str) -> Optional[re.Pattern]:
    """
    Regex que localiza el nombre de la serie/película dentro de un archivo,
    tolerando cualquier separador: 'Breaking.Bad', 'breaking_bad', "Grey's" ~ 'Greys'.
    """
    words = re.findall(r"[a-z0-9]+", fold(name))
    if not words:
        return None
    body = r"[^a-z0-9]*".join(map(re.escape, words))
    return re.compile(r"(?<![a-z0-9])" + body + r"(?![a-z0-9])")


EXTRA_FILE_RE = re.compile(
    r"(?:^|[\s._-])(?:trailer|sample|scene|clip|interview|behindthescenes|deleted|"
    r"deletedscene|featurette|short|other|extra)$|(?:^|[^a-z])sample(?:[^a-z]|$)")


def is_extra_file(p: Path) -> bool:
    """trailer.mkv, pelicula-sample.mkv, algo-featurette.mp4 ... -> se dejan igual."""
    return bool(EXTRA_FILE_RE.search(fold(p.stem)))


def list_files(d: Path) -> List[Path]:
    try:
        entries = list(d.iterdir())
    except OSError:
        return []
    files = [p for p in entries if p.is_file() and not p.name.startswith(".")]
    return sorted(files, key=natural_key)


# ════════════════════════════════════════════════════════════════════════════
#  Idioma y etiquetas de subtítulos / audio externo
# ════════════════════════════════════════════════════════════════════════════

LANG_ALIASES = {
    "es": ["es", "spa", "esp", "spanish", "espanol", "castellano", "latino", "lat"],
    "en": ["en", "eng", "english", "ingles"],
    "pt": ["pt", "por", "portuguese", "portugues", "ptbr", "brazilian", "brasileiro"],
    "fr": ["fr", "fre", "fra", "french", "frances"],
    "de": ["de", "ger", "deu", "german", "aleman"],
    "it": ["it", "ita", "italian", "italiano"],
    "ja": ["ja", "jpn", "jap", "japanese", "japones"],
    "ko": ["ko", "kor", "korean", "coreano"],
    "zh": ["zh", "chi", "zho", "chinese", "chino"],
    "ru": ["ru", "rus", "russian", "ruso"],
    "ca": ["catalan"],
}
LANG_LOOKUP = {alias: code for code, aliases in LANG_ALIASES.items() for alias in aliases}

FLAG_ALIASES = {
    "default": {"default", "predeterminado", "predeterminada"},
    "forced": {"forced", "forzado", "forzados", "forzada", "forzadas"},
    "sdh": {"sdh", "cc", "sordos", "hoh", "hearing"},
}
FLAG_ORDER = ("default", "forced", "sdh")
ALL_FLAGS = set().union(*FLAG_ALIASES.values())


def stream_suffix(stem: str, title_re: Optional[re.Pattern],
                  default_lang: Optional[str]) -> Tuple[str, Optional[str], List[str]]:
    """
    Deduce '.es', '.es.forced', '.en.sdh'... a partir del nombre del archivo.

    Reglas para no confundirse con palabras normales:
      * Se elimina la frase del título ('La Casa de Papel' no es alemán por 'de',
        pero 'La Casa de Papel S01E02.de.srt' sí lo es).
      * Alias de 3+ letras (spa, esp, english...) cuentan en cualquier posición,
        buscando desde el final.
      * Códigos de 2 letras (es, en, de, it...) SOLO cuentan si son la última
        palabra antes de las etiquetas (como en 'Pelicula.es.forced.srt').
    """
    text = fold(stem)
    if title_re:
        text = title_re.sub(" ", text)
    tokens = [t for t in re.split(r"[^a-z0-9]+", text) if t]
    flags = [f for f in FLAG_ORDER if any(t in FLAG_ALIASES[f] for t in tokens)]

    core = list(tokens)
    while core and core[-1] in ALL_FLAGS:
        core.pop()

    lang = None
    for i in range(len(core) - 1, -1, -1):
        t = core[i]
        if t in LANG_LOOKUP and (len(t) >= 3 or i == len(core) - 1):
            lang = LANG_LOOKUP[t]
            break
    if lang is None:
        lang = default_lang

    parts = ([lang] if lang else []) + flags
    return "".join("." + p for p in parts), lang, flags


# ════════════════════════════════════════════════════════════════════════════
#  Motor de deducción de episodios
# ════════════════════════════════════════════════════════════════════════════

@dataclass
class Guess:
    start: int                 # primer episodio
    end: int                   # último episodio (== start salvo episodio doble)
    season: Optional[int]      # temporada leída del nombre (si la trae)
    confidence: str            # alta | media | baja | secuencial
    method: str                # explicación legible


# 1) Explícitos — confianza ALTA
#    S01E01, s1e1, S01.E01, S01E03-E04, S01E03E04, S01E03-04
SXE_RE = re.compile(
    r"(?<![a-z0-9])s(\d{1,3})[\s._-]*e(\d{1,4})(?![\dp])"
    r"(?:(?:[\s._-]*-?[\s._-]*e|[\s._-]*-[\s._-]*)(\d{1,4})(?![\dp]))?")
#    1x01, 1x01-1x02, 1x01-02   (sin confundirse con 1920x1080)
X_RE = re.compile(
    r"(?<![a-z0-9])(\d{1,2})x(\d{2,3})(?![\dp])"
    r"(?:[\s._]*-[\s._]*(?:\d{1,2}x)?(\d{2,3})(?![\dp]))?")

# 2) Palabra clave — confianza MEDIA
#    Ep 5, E05, Episode 5, Episodio 5, Cap 5, Capítulo 5 al 6...
KEYWORD_RE = re.compile(
    r"(?<![a-z])(?:episodio|episode|capitulo|chapter|cap|epi|ep|e)[\s._#-]*(\d{1,4})(?![\dp])"
    r"(?:[\s._]*(?:-|al|a|y|&|to)[\s._]*(?:episodio|episode|capitulo|cap|ep|e)?"
    r"[\s._]*(\d{1,4})(?![\dp]))?")
#    Estilo anime: "[Grupo] Serie - 05 [1080p]"
ANIME_RE = re.compile(r"(?:^|\s)-\s*(\d{1,4})(?:v\d)?(?=\s|$|[\[\(])")
#    Rango suelto "3-4" (solo se usa si la inferencia elige el 3)
BARE_RANGE_RE = re.compile(r"(?<!\d)(\d{1,4})\s*-\s*(\d{1,4})(?!\d)")

# 3) Ruido que NO es número de episodio y se elimina antes de inferir.
NOISE_RES = [re.compile(p) for p in (
    r"\[[0-9a-f]{8}\]",                                     # CRC: [A1B2C3D4]
    r"\b\d{3,4}x\d{3,4}\b",                                 # 1920x1080
    r"\b(?:240|360|480|540|576|720|900|1080|1440|2160|4320)[pi]?\b",
    r"\b(?:4k|8k|uhd|fhd)\b",
    r"\b[xh][ .]?26[45]\b",                                 # x264, h.265
    r"\b(?:hevc|avc|av1|vp9|xvid|divx)\b",
    r"\b(?:8|10|12)[ .-]?bits?\b",                          # 10bit
    r"\b(?:ddp|dd|eac3|ac3|aac|dts|truehd|atmos|flac|opus|mp3)[ .]?[1-9]?(?:\.[01])?\b",
    r"\b[1-9]\.[01](?:ch)?\b",                              # 5.1, 7.1, 2.0
    r"\b(?:18|19|20)\d{2}\b",                               # años
    r"\b(?:hdr10\+?|hdr|dv|dovi|sdr)\b",
    r"\b(?:web[ .-]?dl|web[ .-]?rip|blu[ .-]?ray|bdrip|brrip|hdtv|dvdrip|remux|hdrip)\b",
    r"\b(?:season|temporada|series)[ .-]*\d{1,3}\b",        # 'Season 1' suelto
    r"\bs\d{1,3}\b",                                        # 'S01' suelto (sin E)
    r"\bv[2-9]\b",                                          # v2 (re-release)
    r"\b[a-z]{2}-\d{3}\b",                                  # es-419
)]


def _ep_range(a: int, b: Optional[int]) -> Tuple[int, int]:
    """Acepta episodio doble solo si es coherente (E03-E04, máx. 4 seguidos)."""
    if b is not None and 0 < b - a <= 3:
        return a, b
    return a, a


def _detect_one(stem: str, title_re: Optional[re.Pattern]
                ) -> Tuple[Optional[Guess], List[int], Dict[int, int]]:
    """Devuelve (Guess, [], {}) si hay patrón fiable, o (None, números, rangos)."""
    text = fold(stem).replace("_", " ")
    if title_re:
        text = title_re.sub(" ", text, count=1)

    m = SXE_RE.search(text)
    if m:
        a, b = _ep_range(int(m.group(2)), int(m.group(3)) if m.group(3) else None)
        return Guess(a, b, int(m.group(1)), "alta", "patrón SxxEyy"), [], {}
    m = X_RE.search(text)
    if m:
        a, b = _ep_range(int(m.group(2)), int(m.group(3)) if m.group(3) else None)
        return Guess(a, b, int(m.group(1)), "alta", "patrón 1x01"), [], {}

    for rx in NOISE_RES:
        text = rx.sub(" ", text)

    m = KEYWORD_RE.search(text)
    if m:
        a, b = _ep_range(int(m.group(1)), int(m.group(2)) if m.group(2) else None)
        return Guess(a, b, None, "media", "palabra clave (ep/cap/episodio)"), [], {}
    m = ANIME_RE.search(text)
    if m:
        n = int(m.group(1))
        return Guess(n, n, None, "media", "patrón ' - NN'"), [], {}

    ranges = {}
    for m in BARE_RANGE_RE.finditer(text):
        a, b = _ep_range(int(m.group(1)), int(m.group(2)))
        if b != a:
            ranges[a] = b
    return None, [int(x) for x in re.findall(r"\d+", text)], ranges


def _infer_differential(pending: List[Tuple[Path, List[int], Dict[int, int]]],
                        season: int) -> Dict[Path, Optional[Guess]]:
    """
    Inferencia por ANÁLISIS DIFERENCIAL entre archivos hermanos.

    Idea: en una carpeta de temporada, lo que cambia de un archivo a otro es el
    número de episodio; lo que se repite (calidad, códec, temporada, grupo...) es
    ruido. Se tokenizan los números por posición y:
      1. Se descartan los pares (posición, valor) que se repiten en >=80 % de
         los archivos -> constantes.
      2. De lo que queda, se prefiere la posición con más valores distintos
         (la que 'varía' a lo largo de la temporada).
    """
    out: Dict[Path, Optional[Guess]] = {}
    if not pending:
        return out
    n = len(pending)

    constant = set()
    if n >= 2:
        counts = Counter((i, v) for _, nums, _ in pending for i, v in enumerate(nums))
        threshold = max(2, math.ceil(0.8 * n))
        constant = {k for k, c in counts.items() if c >= threshold}

    distinct: Dict[int, Set[int]] = {}
    for _, nums, _ in pending:
        for i, v in enumerate(nums):
            if (i, v) not in constant:
                distinct.setdefault(i, set()).add(v)
    best_pos = min(distinct, key=lambda i: (-len(distinct[i]), i)) if distinct else None

    method = "inferido por diferencias entre archivos" if n >= 2 else "único número disponible"
    for f, nums, ranges in pending:
        cands = [(i, v) for i, v in enumerate(nums) if (i, v) not in constant and v <= 1999]
        if not cands:
            out[f] = None
            continue
        pos, val = next((c for c in cands if c[0] == best_pos), cands[0])
        end = ranges.get(val, val)
        out[f] = Guess(val, end, None, "baja", method + (" (rango doble)" if end != val else ""))

    # Formato "empaquetado": 101, 102... en la temporada 1 -> S01E01, S01E02...
    found = [g for g in out.values() if g]
    if season > 0 and found and all(g.start >= 100 and g.start // 100 == season
                                    and g.start % 100 > 0 for g in found):
        if len({g.start % 100 for g in found}) == len(found):
            for g in found:
                g.start = g.end = g.start % 100
                g.method += f" + formato empaquetado ({season}01 → S{season:02d}E01)"
    return out


def detect_episodes(files: List[Path], title_re: Optional[re.Pattern],
                    season: int) -> Dict[Path, Optional[Guess]]:
    results: Dict[Path, Optional[Guess]] = {}
    pending: List[Tuple[Path, List[int], Dict[int, int]]] = []
    for f in files:
        guess, nums, ranges = _detect_one(f.stem, title_re)
        if guess:
            results[f] = guess
        else:
            pending.append((f, nums, ranges))
    results.update(_infer_differential(pending, season))
    return results


def sequential_episodes(files: List[Path]) -> Dict[Path, Optional[Guess]]:
    ordered = sorted(files, key=natural_key)
    return {f: Guess(i, i, None, "secuencial", "orden natural del nombre")
            for i, f in enumerate(ordered, 1)}


PART_RE = re.compile(r"(?:^|[\s._-])(?:cd|dvd|part|pt|parte|disc|disk)[\s._-]*(\d{1,2})(?!\d)")


def detect_part(stem: str) -> Optional[int]:
    m = PART_RE.search(fold(stem))
    return int(m.group(1)) if m else None


def episode_code(season: int, start: int, end: int) -> str:
    code = f"S{season:02d}E{start:02d}"
    return code + (f"-E{end:02d}" if end != start else "")


# ════════════════════════════════════════════════════════════════════════════
#  Plan de renombrado
# ════════════════════════════════════════════════════════════════════════════

@dataclass
class Op:
    src: Path
    dst: Path
    kind: str                  # película | episodio | subtítulo | audio
    detail: str = ""           # confianza / idioma / método
    confidence: str = ""


@dataclass
class Plan:
    ops: List[Op] = field(default_factory=list)
    skipped: List[Tuple[Path, str]] = field(default_factory=list)
    ignored: List[Tuple[Path, str]] = field(default_factory=list)
    warnings: List[str] = field(default_factory=list)

    def add(self, src: Path, dst: Path, kind: str, detail: str = "", confidence: str = ""):
        self.ops.append(Op(src, dst, kind, detail, confidence))

    def skip(self, p: Path, reason: str):
        self.skipped.append((p, reason))

    def warn(self, msg: str):
        self.warnings.append(msg)

    @property
    def changes(self) -> List[Op]:
        return [o for o in self.ops if nfc(o.src.name) != nfc(o.dst.name)]

    @property
    def unchanged(self) -> List[Op]:
        return [o for o in self.ops if nfc(o.src.name) == nfc(o.dst.name)]


def plan_movie(d: Path, plan: Plan, args) -> None:
    full, name, _ = clean_title(d.name)
    title_re = title_pattern(name)
    files = list_files(d)

    videos, streams = [], []
    for f in files:
        ext = f.suffix.lower()
        if ext in VIDEO_EXT:
            if is_extra_file(f):
                plan.ignored.append((f, "parece trailer/sample/extra"))
            else:
                videos.append(f)
        elif ext in SUB_EXT or ext in AUDIO_EXT:
            streams.append(f)

    if not videos:
        if streams:
            plan.warn(f"{d.name}: hay subtítulos/audio pero ningún video; se omite.")
        return

    parts: Dict[Path, Optional[int]] = {videos[0]: None}
    multipart = len(videos) > 1
    if multipart:
        parts = {v: detect_part(v.stem) for v in videos}
        nums = list(parts.values())
        if None in nums or len(set(nums)) != len(nums):
            plan.warn(f"{d.name}: tiene {len(videos)} videos sin marcador de parte "
                      f"(cd1, part2...). Si son versiones (1080p/4K), nómbralas a mano como "
                      f"'{full} - 1080p.mkv'. Carpeta omitida.")
            for f in videos + streams:
                plan.skip(f, "película con varios videos ambiguos")
            return

    for v in videos:
        base = full + (f" - part{parts[v]}" if parts[v] else "")
        plan.add(v, d / f"{base}{v.suffix.lower()}", "película")

    for s in streams:
        kind = "subtítulo" if s.suffix.lower() in SUB_EXT else "audio"
        part = detect_part(s.stem) if multipart else None
        if multipart and part is None:
            plan.skip(s, "no se sabe a qué parte (cd1/cd2) pertenece")
            continue
        suffix, lang, _ = stream_suffix(s.stem, title_re, args.sub_lang)
        if not lang:
            plan.warn(f"{d.name}/{s.name}: idioma no detectado; usa --sub-lang es para asignarlo.")
        base = full + (f" - part{part}" if part else "")
        plan.add(s, d / f"{base}{suffix}{s.suffix.lower()}", kind, lang or "sin idioma")


def plan_season(d: Path, season: int, plan: Plan, args) -> None:
    full, name, year = clean_title(d.parent.name)
    if year is None:
        plan.warn(f"{d.parent.name}: la carpeta de la serie no tiene año '(AAAA)'; "
                  f"Jellyfin podría identificarla mal.")
    base_name = name if args.no_year else full
    title_re = title_pattern(name)

    videos, streams = [], []
    for f in list_files(d):
        ext = f.suffix.lower()
        if ext in VIDEO_EXT:
            if is_extra_file(f):
                plan.ignored.append((f, "parece trailer/sample/extra"))
            else:
                videos.append(f)
        elif ext in SUB_EXT or ext in AUDIO_EXT:
            streams.append(f)

    # ── Videos ──────────────────────────────────────────────────────────────
    guesses = sequential_episodes(videos) if args.sequential \
        else detect_episodes(videos, title_re, season)

    owners: Dict[int, List[Path]] = {}
    for f, g in guesses.items():
        if g:
            for e in range(g.start, g.end + 1):
                owners.setdefault(e, []).append(f)
    dupes = {f for fs in owners.values() if len(fs) > 1 for f in fs}

    video_eps: Set[int] = set()
    for f in videos:
        g = guesses.get(f)
        if g is None:
            plan.skip(f, "no se pudo deducir el número de episodio (prueba --sequential)")
            continue
        if f in dupes:
            plan.skip(f, f"episodio {g.start} asignado a más de un archivo")
            continue
        if g.season is not None and g.season != season:
            plan.warn(f"{d.parent.name}/{d.name}/{f.name}: el nombre dice temporada "
                      f"{g.season}, la carpeta es {season}. Se usa la carpeta.")
        video_eps.update(range(g.start, g.end + 1))
        code = episode_code(season, g.start, g.end)
        plan.add(f, d / f"{base_name} {code}{f.suffix.lower()}", "episodio",
                 g.method, g.confidence)

    # ── Subtítulos / audio ──────────────────────────────────────────────────
    if not streams:
        return
    suffixes = {s: stream_suffix(s.stem, title_re, args.sub_lang) for s in streams}
    if args.sequential:
        sguesses: Dict[Path, Optional[Guess]] = {}
        groups: Dict[str, List[Path]] = {}
        for s in streams:
            groups.setdefault(suffixes[s][0] + s.suffix.lower(), []).append(s)
        for group in groups.values():
            sguesses.update(sequential_episodes(group))
    else:
        sguesses = detect_episodes(streams, title_re, season)

    for s in streams:
        g = sguesses.get(s)
        kind = "subtítulo" if s.suffix.lower() in SUB_EXT else "audio"
        if g is None:
            plan.skip(s, "no se pudo deducir el episodio del subtítulo/audio")
            continue
        suffix, lang, _ = suffixes[s]
        if not lang:
            plan.warn(f"{d.name}/{s.name}: idioma no detectado; usa --sub-lang es para asignarlo.")
        if g.start not in video_eps:
            plan.warn(f"{d.name}/{s.name}: corresponde al E{g.start:02d}, que no tiene video "
                      f"renombrado en esta carpeta.")
        code = episode_code(season, g.start, g.end)
        plan.add(s, d / f"{base_name} {code}{suffix}{s.suffix.lower()}", kind,
                 f"{lang or 'sin idioma'} · {g.method}", g.confidence)


def build_plan(roots: List[Path], args) -> Plan:
    plan = Plan()
    for root in roots:
        root = root.expanduser().resolve()
        if not root.exists():
            plan.warn(f"No existe: {root}")
            continue
        if not root.is_dir():
            plan.warn(f"No es una carpeta: {root} (pasa la carpeta que lo contiene)")
            continue

        for dirpath, dirnames, filenames in os.walk(root):
            d = Path(dirpath)
            subdirs = list(dirnames)
            dirnames[:] = sorted((n for n in dirnames
                                  if not n.startswith(".") and n.lower() not in EXTRA_DIRS),
                                 key=natural_key)
            if d.name.lower() in EXTRA_DIRS:
                continue
            media = [f for f in filenames
                     if not f.startswith(".") and Path(f).suffix.lower() in MEDIA_EXT]
            if not media:
                continue

            season = season_number(d.name)
            if season is not None and args.type != "movie":
                plan_season(d, season, plan, args)
                continue

            videos = [f for f in media if Path(f).suffix.lower() in VIDEO_EXT]
            if args.type == "series" or any(season_number(n) is not None for n in subdirs):
                if videos:
                    plan.warn(f"{d}: hay videos fuera de una carpeta de temporada "
                              f"(Season XX / SXX); se omiten.")
                continue
            if args.type == "auto" and len(videos) >= 2 and \
                    sum(bool(SXE_RE.search(fold(v))) for v in videos) >= len(videos) / 2:
                plan.warn(f"{d}: parece una serie sin carpetas de temporada. "
                          f"Crea 'S01/' (o 'Season 01/') y mueve ahí los episodios.")
                continue
            if not TITLE_RE.match(TAG_RE.sub("", nfc(d.name))):
                if videos:
                    plan.warn(f"{d}: no tiene el formato 'Título (Año)'; se omite.")
                continue
            plan_movie(d, plan, args)

    resolve_conflicts(plan)
    return plan


def resolve_conflicts(plan: Plan) -> None:
    """Quita del plan todo lo que pisaría otro archivo. Se repite hasta estabilizar."""
    while True:
        active = plan.changes
        by_dst: Dict[str, List[Op]] = {}
        for op in active:
            by_dst.setdefault(path_key(op.dst), []).append(op)

        moving = {path_key(op.src) for op in active}
        bad: List[Tuple[Op, str]] = []
        for ops in by_dst.values():
            if len(ops) > 1:
                bad += [(op, f"colisión: {len(ops)} archivos quieren llamarse '{op.dst.name}'")
                        for op in ops]
        for op in active:
            k = path_key(op.dst)
            if k != path_key(op.src) and op.dst.exists() and k not in moving:
                bad.append((op, f"ya existe '{op.dst.name}'"))

        if not bad:
            return
        bad_ids = {id(op) for op, _ in bad}
        seen = set()
        for op, reason in bad:
            if id(op) not in seen:
                plan.skip(op.src, reason)
                seen.add(id(op))
        plan.ops = [op for op in plan.ops if id(op) not in bad_ids]


# ════════════════════════════════════════════════════════════════════════════
#  Ejecución atómica en dos fases + log para deshacer
# ════════════════════════════════════════════════════════════════════════════

def execute(pairs: List[Tuple[Path, Path]]) -> None:
    """
    Fase 1: cada origen -> nombre temporal único.
    Fase 2: temporal -> destino final.
    Así funcionan intercambios (A->B, B->A), cadenas y cambios solo de
    mayúsculas en macOS. Si algo falla, se revierte todo lo hecho.
    """
    staged: List[Tuple[Path, Path, Path]] = []
    finished: List[Tuple[Path, Path, Path]] = []
    try:
        for src, dst in pairs:
            tmp = src.with_name(f"{TMP_PREFIX}{uuid.uuid4().hex[:12]}{src.suffix}")
            src.rename(tmp)
            staged.append((src, tmp, dst))
        for src, tmp, dst in staged:
            if dst.exists():   # rename() en Linux sobrescribe en silencio: lo evitamos
                raise FileExistsError(f"El destino apareció durante la ejecución: {dst}")
            tmp.rename(dst)
            finished.append((src, tmp, dst))
    except BaseException:
        print("\n¡Error! Revirtiendo los cambios...", file=sys.stderr)
        for src, tmp, dst in reversed(finished):
            try:
                dst.rename(tmp)
            except OSError as e:
                print(f"  No se pudo revertir {dst} -> {tmp}: {e}", file=sys.stderr)
        for src, tmp, dst in reversed(staged):
            try:
                tmp.rename(src)
            except OSError as e:
                print(f"  No se pudo revertir {tmp} -> {src}: {e}", file=sys.stderr)
        raise


def write_log(ops: List[Op], roots: List[Path]) -> Path:
    LOG_DIR.mkdir(parents=True, exist_ok=True)
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    path = LOG_DIR / f"rename-{stamp}.json"
    i = 1
    while path.exists():
        path = LOG_DIR / f"rename-{stamp}-{i}.json"
        i += 1
    data = {
        "version": 1,
        "created": datetime.now().isoformat(timespec="seconds"),
        "roots": [str(r.expanduser().resolve()) for r in roots],
        "operations": [{"src": str(o.src), "dst": str(o.dst), "kind": o.kind} for o in ops],
    }
    path.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    return path


def available_logs() -> List[Path]:
    if not LOG_DIR.is_dir():
        return []
    return sorted((p for p in LOG_DIR.glob("rename-*.json") if not p.name.endswith(".undone.json")),
                  key=lambda p: p.stat().st_mtime)


# ════════════════════════════════════════════════════════════════════════════
#  Salida en consola
# ════════════════════════════════════════════════════════════════════════════

class Style:
    def __init__(self, enabled: bool):
        self.enabled = enabled

    def __call__(self, text: str, *codes: str) -> str:
        if not self.enabled or not codes:
            return text
        return f"\033[{';'.join(codes)}m{text}\033[0m"


CONF_COLOR = {"alta": "32", "media": "33", "baja": "35", "secuencial": "36"}


def display_dir(d: Path, roots: List[Path]) -> str:
    for r in roots:
        r = r.expanduser().resolve()
        try:
            rel = d.relative_to(r)
            return str(Path(r.name) / rel) if str(rel) != "." else r.name
        except ValueError:
            continue
    return str(d)


def print_plan(plan: Plan, roots: List[Path], st: Style, verbose: bool) -> None:
    changes = plan.changes
    by_dir: Dict[Path, List[Op]] = {}
    for op in changes:
        by_dir.setdefault(op.src.parent, []).append(op)

    for d in sorted(by_dir, key=lambda p: [natural_key(x) for x in p.parts]):
        print("\n" + st(f"📁 {display_dir(d, roots)}", "1", "34"))
        ops = sorted(by_dir[d], key=lambda o: natural_key(o.dst))
        width = min(max(len(o.src.name) for o in ops), 60)
        for o in ops:
            tag = ""
            if o.confidence:
                tag = st(f"[{o.confidence}]", CONF_COLOR.get(o.confidence, "0"))
                if verbose:
                    tag += st(f" {o.detail}", "2")
            elif o.kind in ("subtítulo", "audio"):
                tag = st(f"[{o.detail}]", "2")
            print(f"   {o.src.name:<{width}}  {st('→', '36')}  {st(o.dst.name, '32')}  {tag}")

    if verbose and plan.unchanged:
        print("\n" + st("✔ Ya tienen el nombre correcto:", "1"))
        for o in plan.unchanged:
            print(st(f"   {o.src}", "2"))
    if verbose and plan.ignored:
        print("\n" + st("· Ignorados (extras):", "1"))
        for p, why in plan.ignored:
            print(st(f"   {p}  — {why}", "2"))
    if plan.skipped:
        print("\n" + st("⏭  Omitidos:", "1", "33"))
        for p, why in plan.skipped:
            print(f"   {p}\n      {st(why, '33')}")
    if plan.warnings:
        print("\n" + st("⚠  Advertencias:", "1", "33"))
        for w in plan.warnings:
            print(f"   {w}")

    low = sum(1 for o in changes if o.confidence == "baja")
    print("\n" + st("Resumen:", "1"),
          f"{len(changes)} a renombrar · {len(plan.unchanged)} ya correctos · "
          f"{len(plan.skipped)} omitidos · {len(plan.warnings)} advertencias")
    if low:
        print(st(f"   {low} episodio(s) con confianza BAJA: revísalos antes de aplicar "
                 f"(-v muestra cómo se dedujo cada uno).", "35"))


def confirm(question: str, assume_yes: bool) -> bool:
    if assume_yes:
        return True
    try:
        return input(f"\n{question} [s/N]: ").strip().lower() in ("s", "si", "sí", "y", "yes")
    except (EOFError, KeyboardInterrupt):
        print()
        return False


# ════════════════════════════════════════════════════════════════════════════
#  Comandos
# ════════════════════════════════════════════════════════════════════════════

def cmd_rename(args, st: Style) -> int:
    plan = build_plan(args.paths, args)
    print_plan(plan, args.paths, st, args.verbose)
    changes = plan.changes
    if not changes:
        print("\nNada que renombrar.")
        return 0
    if not args.apply:
        print(st("\nVista previa: no se modificó nada. Añade --apply para renombrar.", "1", "36"))
        return 0
    if not confirm(f"¿Renombrar {len(changes)} archivo(s)?", args.yes):
        print("Cancelado.")
        return 1

    execute([(o.src, o.dst) for o in changes])
    try:
        log = write_log(changes, args.paths)
        print(st(f"\n✔ {len(changes)} archivo(s) renombrados.", "1", "32"))
        print(f"  Log para deshacer: {log}")
        print(f"  Deshacer: {Path(sys.argv[0]).name} --undo --apply")
    except OSError as e:
        print(st(f"\n✔ Renombrado, pero NO se pudo guardar el log ({e}).", "1", "33"))
        print("  Cambios realizados (guárdalos si quieres revertir a mano):")
        for o in changes:
            print(f"  {o.src}  ->  {o.dst}")
    return 0


def cmd_undo(args, st: Style) -> int:
    if args.undo == "latest":
        logs = available_logs()
        if not logs:
            print("No hay ejecuciones para deshacer.")
            return 1
        log_path = logs[-1]
    else:
        log_path = Path(args.undo).expanduser()
    try:
        data = json.loads(log_path.read_text(encoding="utf-8"))
    except (OSError, ValueError) as e:
        print(f"No se pudo leer el log {log_path}: {e}", file=sys.stderr)
        return 1

    pairs = [(Path(o["dst"]), Path(o["src"])) for o in data["operations"]]
    moving = {path_key(cur) for cur, _ in pairs}
    missing = [cur for cur, _ in pairs if not cur.exists()]
    blocked = [orig for cur, orig in pairs
               if orig.exists() and path_key(orig) not in moving and path_key(orig) != path_key(cur)]

    print(st(f"Deshacer: {log_path.name}  ({data.get('created', '?')})", "1"))
    for cur, orig in pairs:
        print(f"   {cur.name}  {st('→', '36')}  {st(orig.name, '32')}")
    if missing or blocked:
        for p in missing:
            print(st(f"   ✗ ya no existe: {p}", "31"))
        for p in blocked:
            print(st(f"   ✗ el nombre original está ocupado: {p}", "31"))
        print(st("\nNo se puede deshacer de forma segura. No se tocó nada.", "1", "31"))
        return 1
    if not args.apply:
        print(st("\nVista previa: añade --apply para revertir.", "1", "36"))
        return 0
    if not confirm(f"¿Revertir {len(pairs)} archivo(s)?", args.yes):
        print("Cancelado.")
        return 1

    execute(pairs)
    log_path.rename(log_path.with_name(log_path.stem + ".undone.json"))
    print(st(f"\n✔ {len(pairs)} archivo(s) devueltos a su nombre original.", "1", "32"))
    return 0


def cmd_list_logs(st: Style) -> int:
    if not LOG_DIR.is_dir() or not any(LOG_DIR.glob("rename-*.json")):
        print(f"Sin historial en {LOG_DIR}")
        return 0
    for p in sorted(LOG_DIR.glob("rename-*.json"), key=lambda x: x.stat().st_mtime):
        try:
            data = json.loads(p.read_text(encoding="utf-8"))
        except (OSError, ValueError):
            continue
        status = st("deshecho", "2") if p.name.endswith(".undone.json") else st("activo", "32")
        print(f"{p.name:<40} {data.get('created', '?'):<20} "
              f"{len(data.get('operations', [])):>4} archivos  {status}")
        for r in data.get("roots", []):
            print(st(f"    {r}", "2"))
    return 0


def main(argv: Optional[List[str]] = None) -> int:
    p = argparse.ArgumentParser(
        prog="jellyfin_renamer",
        description="Renombra archivos según la convención de Jellyfin. "
                    "Por defecto solo muestra una vista previa.",
        formatter_class=argparse.RawDescriptionHelpFormatter,
        epilog="Ejemplos:" + __doc__.split("Ejemplos:")[1].split("Requiere")[0].rstrip())
    p.add_argument("paths", nargs="*", type=Path,
                   help="Biblioteca (Peliculas/, Series/), una película, una serie o una temporada")
    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--apply", action="store_true", help="aplicar los cambios")
    mode.add_argument("--dry-run", "--preview", action="store_true",
                      help="solo vista previa (comportamiento por defecto)")
    p.add_argument("-y", "--yes", action="store_true", help="no pedir confirmación con --apply")
    p.add_argument("--type", choices=("auto", "movie", "series"), default="auto",
                   help="forzar el tipo de contenido (por defecto: auto)")
    p.add_argument("--no-year", action="store_true",
                   help="omitir el año en los episodios: 'Breaking Bad S01E01' "
                        "(por defecto: 'Breaking Bad (2008) S01E01')")
    p.add_argument("--sub-lang", metavar="CÓDIGO",
                   help="idioma para subtítulos/audio sin idioma detectable (ej. es)")
    p.add_argument("--sequential", action="store_true",
                   help="numerar episodios por orden natural en vez de deducirlos")
    p.add_argument("--undo", nargs="?", const="latest", metavar="LOG",
                   help="deshacer la última ejecución (o el LOG indicado)")
    p.add_argument("--list-logs", action="store_true", help="ver historial de ejecuciones")
    p.add_argument("-v", "--verbose", action="store_true",
                   help="mostrar método de deducción, archivos ya correctos e ignorados")
    p.add_argument("--no-color", action="store_true", help="desactivar colores")
    args = p.parse_args(argv)

    st = Style(sys.stdout.isatty() and not args.no_color and "NO_COLOR" not in os.environ)
    if args.list_logs:
        return cmd_list_logs(st)
    if args.undo:
        return cmd_undo(args, st)
    if not args.paths:
        p.error("indica al menos una ruta (o usa --undo / --list-logs)")
    return cmd_rename(args, st)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        sys.exit(130)
