#!/usr/bin/env python3
"""
renombrar_episodios.py: renombra archivos a ids consecutivos (1.mkv, 2.mp4, ...)
respetando el orden temporada -> capítulo que sugieren sus nombres.

MODOS
  (default) / --dry-run / --preview   Muestra el plan. No toca nada.
  --apply                             Aplica (pide confirmación; -y la omite) y
                                      guarda un log JSON para poder deshacer.
  --undo LOG [--apply]                Revierte un apply usando su log (también
                                      hace preview por defecto).

CÓMO SE ORDENA (por archivo, sobre el nombre sin extensión)
  0. Normalización: minúsculas, sin acentos y sin el "ruido" típico de releases
     (1080p, x265, 10bit, DDP5.1, (2008), [ABCD1234]...) para que esos dígitos
     no se confundan con temporada/capítulo. Se desactiva con --no-clean.
  1. Etiquetas explícitas, en este orden de prioridad:
       S01E02, s1.e2, S01 - E02           -> (1, 2)
       1x02                               -> (1, 2)
       temporada/season/temp/t + número   y/o
       capitulo/episodio/episode/chapter/cap/ep/ch/e/c + número
     Si solo aparece una de las dos etiquetas, la parte que falta se toma del
     número "suelto" más cercano (el primero después de la temporada, o el
     último antes del capítulo). Si no hay ninguno, vale 0:
       archivotemporada1cap.mkv           -> (1, 0)
  2. Sin etiquetas: se extraen los grupos de dígitos; el primero es la
     temporada y el segundo el capítulo. Lo que falte vale 0, así que un
     nombre sin dígitos queda como (0, 0).
  Se ordena por (temporada, capítulo) y se desempata con el orden natural del
  nombre, así el resultado siempre es determinista.

  Cada directorio se numera por separado (con -r, la numeración reinicia en
  cada subdirectorio). La extensión original se conserva tal cual.

EJEMPLOS
  python3 renombrar_episodios.py ~/Series/MiSerie
  python3 renombrar_episodios.py ~/Series -r
  python3 renombrar_episodios.py ~/Series -r --apply
  python3 renombrar_episodios.py ~/Series -r --ext mkv,mp4 --pad 2 --apply -y
  python3 renombrar_episodios.py --undo ~/Series/.renombrar-log-20261217-090500.json --apply

Solo usa la biblioteca estándar. Python 3.8+.
"""

from __future__ import annotations

import argparse
import errno
import json
import os
import re
import secrets
import shlex
import sys
import unicodedata
from collections import Counter
from dataclasses import dataclass, field
from datetime import datetime
from pathlib import Path
from typing import Iterator, List, Optional, Tuple

# --------------------------------------------------------------------------- #
# Configuración
# --------------------------------------------------------------------------- #

DEFAULT_EXTS = frozenset({
    "mkv", "mp4", "m4v", "avi", "mov", "wmv", "flv", "webm",
    "ts", "m2ts", "mts", "mpg", "mpeg", "3gp", "ogv", "vob",
})

LOG_PREFIX = ".renombrar-log-"   # oculto: nunca entra como candidato a renombrar
TMP_PREFIX = ".renombrar-tmp-"   # nombres temporales de la fase 1

Pair = Tuple[str, str]           # (nombre_actual, nombre_nuevo)

# --------------------------------------------------------------------------- #
# Expresiones regulares (se aplican sobre texto ya normalizado: minúsculas y
# sin acentos)
# --------------------------------------------------------------------------- #

_B = r"(?<![a-z0-9])"    # inicio de token: sin letra/dígito pegado antes
_E = r"(?![a-z0-9])"     # fin de token: sin letra/dígito pegado después
_NL = r"(?<![a-z])"      # sin letra antes: evita que la 's' de "friends2" cuente
_SEP = r"[\s._-]*"       # separadores tolerados entre etiqueta y número

# Ruido de releases cuyos dígitos NO son temporada ni capítulo.
NOISE_RE = re.compile("|".join([
    r"\[[0-9a-f]{8}\]",                          # CRC32 de fansubs: [ABCD1234]
    r"[(\[]\s*(?:19|20)\d{2}\s*[)\]]",           # año entre () o []: (2008)
    _B + r"\d{3,4}x\d{3,4}" + _E,                # resolución: 1920x1080
    _B + r"\d{3,4}[pi]" + _E,                    # 720p, 1080p, 1080i
    _B + r"[248]k" + _E,                         # 4k
    _B + r"[xh]\.?26[45]" + _E,                  # x264, h.265
    _B + r"\d{1,2}[\s-]?bits?" + _E,             # 10bit, 10-bit
    _B + r"hdr10\+?" + _E,                       # hdr10, hdr10+
    _B + r"(?:e?ac-?3|ddp?|dd\+|dts(?:-?hd)?|truehd|aac|flac|opus)"
         r"[\s.]?\d\.\d" + _E,                   # audio + canales: ddp5.1, aac2.0
    _B + r"(?:e?ac-?3|mp3|av1|vp9|\dch)" + _E,   # códecs/canales sueltos con dígitos
]))

# S01E02, s1e2, s01.e02, S01 - E02
SE_RE = re.compile(_NL + r"s" + _SEP + r"(\d{1,3})" + _SEP + r"e" + _SEP + r"(\d{1,4})(?!\d)")
# 1x02 (máx. 2 dígitos de temporada para no confundir con 1920x1080)
NX_RE = re.compile(_B + r"(\d{1,2})x(\d{1,3})(?!\d)")
# Palabras completas no exigen separador ("archivotemporada1"); las
# abreviaturas sí exigen que no haya una letra pegada antes.
SEASON_RE = re.compile(
    r"(?:temporada|season|" + _NL + r"(?:temp|t|s))" + _SEP + r"(\d{1,3})(?!\d)"
)
EPISODE_RE = re.compile(
    r"(?:capitulo|episodio|episode|chapter|" + _NL + r"(?:cap|epi|ep|ch|e|c))"
    + _SEP + r"(\d{1,4})(?!\d)"
)
DIGITS_RE = re.compile(r"\d+")

# --------------------------------------------------------------------------- #
# Salida con color (solo si es una terminal real y NO_COLOR no está definido)
# --------------------------------------------------------------------------- #

_COLOR = (
    sys.stdout.isatty()
    and os.environ.get("NO_COLOR") is None
    and os.environ.get("TERM") != "dumb"
)
BOLD, DIM, RED, GREEN, YELLOW, CYAN = "1", "2", "31", "32", "33", "36"


def style(text: str, code: str) -> str:
    return f"\033[{code}m{text}\033[0m" if _COLOR else text


def warn(msg: str) -> None:
    print(style(f"⚠ {msg}", YELLOW), file=sys.stderr)


def fail(msg: str) -> None:
    print(style(f"✖ {msg}", RED), file=sys.stderr)


# --------------------------------------------------------------------------- #
# Parseo del nombre -> (temporada, capítulo)
# --------------------------------------------------------------------------- #

@dataclass(frozen=True)
class Key:
    season: int
    episode: int
    method: str   # qué regla decidió la clave; se muestra en el preview


def normalize(text: str) -> str:
    """Minúsculas y sin acentos: 'Capítulo' -> 'capitulo', '１' -> '1'."""
    decomposed = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in decomposed if not unicodedata.combining(ch)).casefold()


def natural_key(text: str) -> tuple:
    """Orden natural: 'cap2' < 'cap10'. Posiciones pares = texto, impares = int."""
    parts = re.split(r"(\d+)", normalize(text))
    return tuple(int(p) if i % 2 else p for i, p in enumerate(parts))


def parse_key(filename: str, clean: bool = True) -> Key:
    """Calcula (temporada, capítulo) a partir del nombre del archivo."""
    text = normalize(Path(filename).stem)
    if clean:
        text = NOISE_RE.sub(" ", text)

    # 1a. Patrones compactos, los más confiables.
    m = SE_RE.search(text)
    if m:
        return Key(int(m[1]), int(m[2]), "SxxExx")
    m = NX_RE.search(text)
    if m:
        return Key(int(m[1]), int(m[2]), "NxNN")

    # 1b. Etiquetas sueltas (temporada / capítulo).
    s = SEASON_RE.search(text)
    e = EPISODE_RE.search(text)
    if s and e:
        return Key(int(s[1]), int(e[1]), "etiquetas")
    if s:
        after = DIGITS_RE.findall(text, s.end())
        if after:
            return Key(int(s[1]), int(after[0]), "etiquetas+díg")
        return Key(int(s[1]), 0, "etiquetas")
    if e:
        before = DIGITS_RE.findall(text, 0, e.start())
        if before:
            return Key(int(before[-1]), int(e[1]), "etiquetas+díg")
        return Key(0, int(e[1]), "etiquetas")

    # 2. Sin etiquetas: 1er número = temporada, 2º = capítulo, lo que falte = 0.
    nums = [int(d) for d in DIGITS_RE.findall(text)]
    if not nums:
        return Key(0, 0, "sin dígitos")
    return Key(nums[0], nums[1] if len(nums) > 1 else 0, "dígitos")


# --------------------------------------------------------------------------- #
# Plan de renombrado
# --------------------------------------------------------------------------- #

@dataclass
class Item:
    src: str
    dst: str
    key: Optional[Key] = None   # None en planes de --undo

    @property
    def changed(self) -> bool:
        return self.src != self.dst


@dataclass
class DirPlan:
    path: Path
    items: List[Item] = field(default_factory=list)
    problems: List[str] = field(default_factory=list)   # bloquean el directorio
    notes: List[str] = field(default_factory=list)      # avisos informativos

    @property
    def pairs(self) -> List[Pair]:
        return [(i.src, i.dst) for i in self.items if i.changed]

    @property
    def actionable(self) -> bool:
        return not self.problems and bool(self.pairs)


def is_candidate(path: Path, exts: Optional[frozenset]) -> bool:
    """Archivo regular, no oculto y (si hay filtro) con extensión permitida."""
    if path.name.startswith("."):
        return False
    if exts is not None and path.suffix[1:].lower() not in exts:
        return False
    try:
        return path.is_file() and not path.is_symlink()
    except OSError:
        return False


def find_conflicts(directory: Path, pairs: List[Pair]) -> List[str]:
    """Detecta orígenes inexistentes y destinos ocupados por algo que NO se mueve.

    La comparación de destinos ignora mayúsculas/minúsculas para ser seguros
    también en sistemas de archivos case-insensitive (APFS por defecto en macOS).
    """
    try:
        entries = os.listdir(directory)
    except OSError as exc:
        return [f"no se pudo leer el directorio: {exc.strerror}"]
    present = set(entries)
    moving = {src.casefold() for src, _ in pairs}
    occupied = {name.casefold() for name in entries} - moving
    problems = []
    for src, dst in pairs:
        if src not in present:
            problems.append(f"'{src}' no existe")
        elif dst.casefold() in occupied:
            problems.append(f"'{dst}' ya existe y no forma parte del renombrado")
    return problems


def plan_directory(directory: Path, names: List[str], start: int, pad: int,
                   clean: bool) -> DirPlan:
    keyed = sorted(
        ((parse_key(n, clean), n) for n in names),
        key=lambda kn: (kn[0].season, kn[0].episode, natural_key(kn[1])),
    )
    plan = DirPlan(directory)
    for number, (key, name) in enumerate(keyed, start=start):
        new_name = str(number).zfill(pad) + Path(name).suffix
        plan.items.append(Item(name, new_name, key))

    repeated = [k for k, c in Counter((k.season, k.episode) for k, _ in keyed).items() if c > 1]
    if repeated:
        shown = ", ".join(f"T{s} C{e}" for s, e in repeated[:5])
        more = " …" if len(repeated) > 5 else ""
        plan.notes.append(
            f"{len(repeated)} clave(s) repetida(s) ({shown}{more}); "
            "se desempató por orden natural del nombre."
        )

    plan.problems = find_conflicts(directory, plan.pairs)
    return plan


def iter_directories(root: Path, recursive: bool, errors: List[str]) -> Iterator[Path]:
    if not recursive:
        yield root
        return

    def on_error(exc: OSError) -> None:
        errors.append(f"No se pudo leer {exc.filename}: {exc.strerror}")

    # os.walk no sigue enlaces simbólicos a directorios (evita ciclos).
    for dirpath, dirnames, _ in os.walk(root, onerror=on_error):
        dirnames[:] = sorted((d for d in dirnames if not d.startswith(".")), key=natural_key)
        yield Path(dirpath)


def build_plans(root: Path, recursive: bool, exts: Optional[frozenset], start: int,
                pad: int, min_files: int, clean: bool) -> Tuple[List[DirPlan], List[str]]:
    plans: List[DirPlan] = []
    errors: List[str] = []
    for directory in iter_directories(root, recursive, errors):
        try:
            names = os.listdir(directory)
        except OSError as exc:
            errors.append(f"No se pudo leer {directory}: {exc.strerror}")
            continue
        selected = [n for n in names if is_candidate(directory / n, exts)]
        if selected and len(selected) >= min_files:
            plans.append(plan_directory(directory, selected, start, pad, clean))
    return plans, errors


# --------------------------------------------------------------------------- #
# Ejecución
# --------------------------------------------------------------------------- #

class RollbackError(RuntimeError):
    """Falló un renombrado y además no se pudo revertir todo."""


def rename_batch(directory: Path, pairs: List[Pair], token: str) -> None:
    """Renombra en dos fases: origen -> temporal -> destino.

    Así los intercambios (p. ej. '1.mkv' -> '2.mkv' mientras '0.mkv' -> '1.mkv')
    nunca pisan un archivo. Si algo falla, o hay Ctrl+C, deshace en orden inverso
    todo lo que ya se movió en este directorio.
    """
    moves: List[Tuple[Path, Path]] = []
    try:
        temps = []
        for i, (src, _) in enumerate(pairs):
            origin, tmp = directory / src, directory / f"{TMP_PREFIX}{token}-{i}"
            os.rename(origin, tmp)
            moves.append((origin, tmp))
            temps.append(tmp)
        for tmp, (_, dst) in zip(temps, pairs):
            target = directory / dst
            # os.rename sobrescribe en POSIX; no queremos eso jamás.
            if os.path.lexists(target):
                raise FileExistsError(errno.EEXIST, "el destino ya existe", str(target))
            os.rename(tmp, target)
            moves.append((tmp, target))
    except BaseException as exc:
        stranded = []
        for before, after in reversed(moves):
            try:
                os.rename(after, before)
            except OSError as undo_exc:
                stranded.append(f"{after.name} (debía volver a {before.name}): {undo_exc.strerror}")
        if stranded:
            raise RollbackError(
                "falló el renombrado y no se pudo revertir por completo:\n    "
                + "\n    ".join(stranded)
            ) from exc
        raise


def write_json(path: Path, data: dict) -> None:
    """Escritura atómica: archivo temporal + os.replace."""
    tmp = path.with_name(path.name + ".tmp")
    tmp.write_text(json.dumps(data, ensure_ascii=False, indent=2), encoding="utf-8")
    os.replace(tmp, path)


def apply_plans(plans: List[DirPlan], root: Path, log_path: Optional[Path]) -> Tuple[int, int]:
    """Aplica cada directorio por separado. Devuelve (renombrados, dirs_fallidos)."""
    token = secrets.token_hex(4)
    log = {
        "version": 1,
        "created": datetime.now().isoformat(timespec="seconds"),
        "root": str(root),
        "operations": [],
    }
    if log_path:
        write_json(log_path, log)   # si no se puede escribir el log, no se toca nada

    renamed = failed = 0
    for plan in plans:
        if not plan.actionable:
            continue
        pairs = plan.pairs
        try:
            rename_batch(plan.path, pairs, token)
        except RollbackError as exc:
            failed += 1
            fail(f"{plan.path}: {exc}")
            continue
        except OSError as exc:
            failed += 1
            fail(f"{plan.path}: {exc.strerror or exc} (cambios de este directorio revertidos)")
            continue
        renamed += len(pairs)
        if log_path:
            log["operations"].extend(
                {"dir": str(plan.path), "old": src, "new": dst} for src, dst in pairs
            )
            write_json(log_path, log)   # se actualiza tras cada directorio

    if log_path and not log["operations"]:
        try:
            log_path.unlink()   # nada se renombró: no dejamos un log vacío
        except OSError:
            pass
    return renamed, failed


def new_log_path(root: Path) -> Path:
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    path = root / f"{LOG_PREFIX}{stamp}.json"
    n = 2
    while path.exists():
        path = root / f"{LOG_PREFIX}{stamp}-{n}.json"
        n += 1
    return path


def load_undo_plans(log_file: Path) -> Tuple[List[DirPlan], Path]:
    data = json.loads(log_file.read_text(encoding="utf-8"))
    by_dir: dict = {}
    for op in data["operations"]:
        by_dir.setdefault(op["dir"], []).append(Item(op["new"], op["old"]))
    plans = []
    for directory, items in by_dir.items():
        plan = DirPlan(Path(directory), items)
        plan.problems = find_conflicts(plan.path, plan.pairs)
        plans.append(plan)
    return plans, Path(data.get("root") or log_file.parent)


# --------------------------------------------------------------------------- #
# Presentación
# --------------------------------------------------------------------------- #

def display_path(path: Path, root: Path) -> str:
    try:
        rel = path.relative_to(root)
    except ValueError:
        return str(path)
    return "./" if str(rel) == "." else f"./{rel}/"


def print_plans(plans: List[DirPlan], root: Path) -> None:
    for plan in plans:
        n_changes = len(plan.pairs)
        print(style(f"{display_path(plan.path, root)}", BOLD)
              + style(f"  ({len(plan.items)} archivo(s), {n_changes} cambio(s))", DIM))
        w_src = min(max(len(i.src) for i in plan.items), 70)
        w_dst = max(len(i.dst) for i in plan.items)
        for it in plan.items:
            info = f"   T{it.key.season} C{it.key.episode} · {it.key.method}" if it.key else ""
            if it.changed:
                print(f"  {it.src:<{w_src}}  {style('→', CYAN)}  {it.dst:<{w_dst}}{style(info, DIM)}")
            else:
                print(style(f"  {it.src:<{w_src}}  =  {it.dst:<{w_dst}}{info}", DIM))
        for note in plan.notes:
            print(style(f"  ⚠ {note}", YELLOW))
        for problem in plan.problems:
            print(style(f"  ✖ {problem}", RED))
        if plan.problems:
            print(style("  ✖ Este directorio se omitirá.", RED))
        print()


def print_summary(plans: List[DirPlan]) -> Tuple[int, int, int]:
    total = sum(len(p.pairs) for p in plans if p.actionable)
    dirs = sum(1 for p in plans if p.actionable)
    blocked = sum(1 for p in plans if p.problems)
    line = f"Resumen: {total} archivo(s) por renombrar en {dirs} directorio(s)"
    if blocked:
        line += style(f", {blocked} directorio(s) bloqueado(s) por conflictos", RED)
    print(style(line, BOLD))
    return total, dirs, blocked


def confirm(question: str) -> bool:
    try:
        answer = input(f"{question} [s/N] ")
    except EOFError:
        return False
    return answer.strip().lower() in {"s", "si", "sí", "y", "yes"}


# --------------------------------------------------------------------------- #
# CLI
# --------------------------------------------------------------------------- #

def parse_exts(value: str) -> frozenset:
    exts = frozenset(e.strip().lstrip(".").lower() for e in value.split(",") if e.strip())
    if not exts:
        raise argparse.ArgumentTypeError("lista de extensiones vacía")
    return exts


def non_negative(value: str) -> int:
    n = int(value)
    if n < 0:
        raise argparse.ArgumentTypeError("debe ser >= 0")
    return n


def positive(value: str) -> int:
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("debe ser >= 1")
    return n


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(
        prog="renombrar_episodios.py",
        description=__doc__,
        formatter_class=argparse.RawDescriptionHelpFormatter,
    )
    p.add_argument("ruta", nargs="?", default=".", type=Path,
                   help="directorio raíz (por defecto, el actual)")
    p.add_argument("-r", "--recursive", action="store_true",
                   help="procesa también cada subdirectorio; la numeración reinicia en cada uno")

    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", "--preview", action="store_true",
                      help="solo muestra el plan (comportamiento por defecto)")
    mode.add_argument("--apply", action="store_true", help="aplica los cambios")
    p.add_argument("-y", "--yes", action="store_true",
                   help="con --apply, no pide confirmación")

    filt = p.add_mutually_exclusive_group()
    filt.add_argument("--ext", type=parse_exts, default=DEFAULT_EXTS, metavar="EXT[,EXT...]",
                      help="extensiones a considerar (por defecto: "
                           + ",".join(sorted(DEFAULT_EXTS)) + ")")
    filt.add_argument("--all-files", action="store_true",
                      help="cualquier archivo no oculto, sin filtrar por extensión")

    p.add_argument("--start", type=non_negative, default=1, metavar="N",
                   help="número inicial (por defecto 1)")
    p.add_argument("--pad", type=non_negative, default=0, metavar="N",
                   help="rellena con ceros a N dígitos: --pad 2 -> 01.mkv (por defecto sin relleno)")
    p.add_argument("--min-files", type=positive, default=1, metavar="N",
                   help="omite directorios con menos de N archivos candidatos (por defecto 1)")
    p.add_argument("--no-clean", action="store_true",
                   help="no quita el ruido de releases (1080p, x265, ...) antes de buscar números")
    p.add_argument("--undo", type=Path, metavar="LOG",
                   help="revierte un --apply anterior usando su log JSON")
    return p.parse_args(argv)


def finish_apply(plans: List[DirPlan], root: Path, args: argparse.Namespace,
                 log_path: Optional[Path], verb: str) -> int:
    total, dirs, blocked = print_summary(plans)
    if not args.apply:
        print(style("Dry-run: no se modificó nada. Agrega --apply para aplicar.", CYAN))
        return 1 if blocked else 0
    if total == 0:
        print("Nada que aplicar.")
        return 1 if blocked else 0
    if not args.yes and not confirm(f"¿{verb} {total} archivo(s) en {dirs} directorio(s)?"):
        print("Cancelado. No se modificó nada.")
        return 1

    renamed, failed = apply_plans(plans, root, log_path)
    color = GREEN if not failed else YELLOW
    print(style(f"Listo: {renamed} archivo(s) renombrado(s).", color)
          + (style(f" {failed} directorio(s) fallaron.", RED) if failed else ""))
    if log_path and renamed:
        print(f"Log para deshacer: {log_path}")
        print(style(f"  python3 {shlex.quote(sys.argv[0])} --undo {shlex.quote(str(log_path))} --apply", DIM))
    return 1 if (failed or blocked) else 0


def run_undo(args: argparse.Namespace) -> int:
    log_file = args.undo.expanduser().resolve()
    try:
        plans, root = load_undo_plans(log_file)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        fail(f"No se pudo leer el log {log_file}: {exc}")
        return 1
    print(style(f"Deshacer con: {log_file}", BOLD))
    print(style(f"Raíz: {root}", DIM) + "\n")
    if not plans:
        print("El log no tiene operaciones.")
        return 0
    print_plans(plans, root)
    return finish_apply(plans, root, args, log_path=None, verb="Revertir")


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    if args.undo:
        return run_undo(args)

    root = args.ruta.expanduser().resolve()
    if not root.is_dir():
        fail(f"No es un directorio: {root}")
        return 2

    exts = None if args.all_files else args.ext
    plans, errors = build_plans(root, args.recursive, exts, args.start, args.pad,
                                args.min_files, clean=not args.no_clean)

    print(style(f"Raíz: {root}", BOLD) + style("  (recursivo)" if args.recursive else "", DIM) + "\n")
    for err in errors:
        warn(err)
    if not plans:
        filtro = "cualquier extensión" if exts is None else ", ".join(sorted(exts))
        print(f"No se encontraron archivos candidatos ({filtro}).")
        if not args.recursive:
            print(style("¿Están en subdirectorios? Prueba con -r.", DIM))
        return 1 if errors else 0

    print_plans(plans, root)
    log_path = new_log_path(root) if args.apply else None
    code = finish_apply(plans, root, args, log_path, verb="Renombrar")
    return code or (1 if errors else 0)


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        print("\nInterrumpido. El directorio en curso se revirtió.", file=sys.stderr)
        sys.exit(130)