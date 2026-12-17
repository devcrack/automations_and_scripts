#!/usr/bin/env python3
"""
%(prog)s: mueve los archivos que están en subdirectorios a su directorio padre.

MODOS
  (default) / --dry-run / --preview   Muestra el plan. No toca nada.
  --apply                             Aplica (pide confirmación; -y la omite) y
                                      guarda un log para poder deshacer.
  --undo LOG [--apply]                Revierte un apply usando su log (también
                                      hace preview por defecto).

A DÓNDE VA CADA ARCHIVO
  Por defecto cada archivo sube UN nivel, a la carpeta padre de la suya:
      raiz/Temporada 1/ep1.mkv          -> raiz/ep1.mkv
      raiz/Serie/Temporada 1/ep1.mkv    -> raiz/Serie/ep1.mkv
  Con --flatten todo termina directamente en la raíz que le pasas:
      raiz/Serie/Temporada 1/ep1.mkv    -> raiz/ep1.mkv
  Los archivos que ya están en la raíz nunca se mueven.
  --max-depth N limita qué subcarpetas se revisan (1 = solo las hijas directas).

CHOQUES DE NOMBRES (nunca se sobrescribe nada)
  --conflict skip    (default) el archivo no se mueve y se reporta. Si varios
                     archivos quieren el mismo nombre, no se mueve ninguno de ellos.
  --conflict suffix  agrega " (1)", " (2)"...:  1.mkv -> "1 (1).mkv"
  --prefix           antepone la carpeta de origen a TODOS los archivos movidos:
                     Temporada 1/1.mkv -> "Temporada 1 - 1.mkv" (separador: --sep).
                     Con --flatten usa la ruta completa: "Serie - Temporada 1 - 1.mkv"

CARPETAS VACÍAS
  El preview indica qué carpetas quedarían vacías. Con --remove-empty se borran
  (solo si de verdad quedan vacías: un archivo oculto como .DS_Store lo impide).

QUÉ SE MUEVE
  Archivos regulares no ocultos. Se ignoran los enlaces simbólicos, las carpetas
  ocultas (.git, .Trash...) y los logs de este script y de renombrar_episodios.
  --ext mkv,mp4 filtra por extensión; --hidden incluye archivos/carpetas ocultos.

EJEMPLOS
  python3 %(prog)s ~/Series/MiSerie
  python3 %(prog)s ~/Series/MiSerie --apply --remove-empty
  python3 %(prog)s ~/Series/MiSerie --flatten --prefix --apply
  python3 %(prog)s ~/Series/MiSerie --conflict suffix --ext mkv,mp4 --apply -y
  python3 %(prog)s --undo ~/Series/MiSerie/.subir-log-20261217-122100.jsonl --apply

Solo usa la biblioteca estándar. Python 3.8+.
"""

from __future__ import annotations

import argparse
import errno
import json
import os
import re
import shlex
import shutil
import sys
import unicodedata
from collections import Counter, defaultdict
from dataclasses import dataclass
from datetime import datetime
from pathlib import Path
from typing import Dict, List, Optional, Set, Tuple

LOG_PREFIX = ".subir-log-"
# Archivos propios (de este script y del renombrador) que nunca se mueven.
OWN_PREFIXES = (LOG_PREFIX, ".renombrar-log-", ".renombrar-tmp-")

# --------------------------------------------------------------------------- #
# Salida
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


def normalize(text: str) -> str:
    decomposed = unicodedata.normalize("NFKD", text)
    return "".join(ch for ch in decomposed if not unicodedata.combining(ch)).casefold()


def natural_key(text: str) -> tuple:
    """Orden natural: 'Temporada 2' < 'Temporada 10'."""
    parts = re.split(r"(\d+)", normalize(text))
    return tuple(int(p) if i % 2 else p for i, p in enumerate(parts))


def rel(path: Path, root: Path) -> str:
    try:
        r = path.relative_to(root)
    except ValueError:
        return str(path)
    return "./" if str(r) == "." else f"./{r}"


# --------------------------------------------------------------------------- #
# Escaneo y plan
# --------------------------------------------------------------------------- #

@dataclass
class Move:
    src: Path
    dst: Optional[Path] = None   # None = no se mueve
    reason: str = ""             # motivo, cuando no se mueve


def scan(root: Path, include_hidden: bool, exts: Optional[frozenset],
         max_depth: Optional[int]) -> Tuple[List[Path], int, List[str]]:
    """Devuelve (archivos en subdirectorios, enlaces ignorados, errores)."""
    files: List[Path] = []
    links = 0
    errors: List[str] = []

    def on_error(exc: OSError) -> None:
        errors.append(f"No se pudo leer {exc.filename}: {exc.strerror}")

    # os.walk no entra en enlaces simbólicos a carpetas (evita ciclos).
    for dirpath, dirnames, filenames in os.walk(root, onerror=on_error):
        here = Path(dirpath)
        depth = len(here.relative_to(root).parts)
        if max_depth is not None and depth >= max_depth:
            dirnames[:] = []
        else:
            dirnames[:] = sorted(
                (d for d in dirnames if include_hidden or not d.startswith(".")),
                key=natural_key,
            )
        if depth == 0:
            continue   # los archivos de la raíz no se mueven
        for name in sorted(filenames, key=natural_key):
            if name.startswith(OWN_PREFIXES):
                continue
            if not include_hidden and name.startswith("."):
                continue
            if exts is not None and Path(name).suffix[1:].lower() not in exts:
                continue
            path = here / name
            if path.is_symlink():
                links += 1
            elif path.is_file():
                files.append(path)
    return files, links, errors


def destination_dir(src: Path, root: Path, flatten: bool) -> Path:
    return root if flatten else src.parent.parent


def target_name(src: Path, root: Path, flatten: bool, prefix: bool, sep: str) -> str:
    if not prefix:
        return src.name
    label = sep.join(src.parent.relative_to(root).parts) if flatten else src.parent.name
    return f"{label}{sep}{src.name}"


def numbered(name: str, n: int) -> str:
    p = Path(name)
    return f"{p.stem} ({n}){p.suffix}"


def build_plan(root: Path, files: List[Path], flatten: bool, prefix: bool,
               sep: str, conflict: str) -> List[Move]:
    """Decide destino y nombre de cada archivo sin tocar el disco.

    Se procesa de menor a mayor profundidad: en el modo "un nivel", los archivos
    de raiz/A salen antes de que lleguen los de raiz/A/B, así que un nombre que
    se libera puede volver a ocuparse sin chocar.
    """
    ordered = sorted(
        files,
        key=lambda p: (len(p.relative_to(root).parts), natural_key(str(p.relative_to(root)))),
    )
    wanted = [(f, destination_dir(f, root, flatten), target_name(f, root, flatten, prefix, sep))
              for f in ordered]
    demand = Counter((d, n.casefold()) for _, d, n in wanted)

    listing: Dict[Path, Set[str]] = {}
    leaving: Dict[Path, Set[str]] = defaultdict(set)    # nombres que saldrán de cada carpeta
    arriving: Dict[Path, Set[str]] = defaultdict(set)   # nombres ya asignados en cada destino

    def occupied(directory: Path, name_cf: str) -> bool:
        # Comparación sin mayúsculas/minúsculas: segura también en macOS (APFS).
        if directory not in listing:
            try:
                listing[directory] = {n.casefold() for n in os.listdir(directory)}
            except OSError:
                listing[directory] = set()
        if name_cf in arriving[directory]:
            return True
        return name_cf in listing[directory] and name_cf not in leaving[directory]

    moves: List[Move] = []
    for src, dest_dir, name in wanted:
        if conflict == "skip":
            others = demand[(dest_dir, name.casefold())] - 1
            if others:
                moves.append(Move(src, None, f"choca con {others} archivo(s) más que irían a '{name}'"))
                continue
            if occupied(dest_dir, name.casefold()):
                moves.append(Move(src, None, f"'{name}' ya existe en {rel(dest_dir, root)}"))
                continue
        else:   # suffix
            base, n = name, 1
            while occupied(dest_dir, name.casefold()):
                name, n = numbered(base, n), n + 1
        arriving[dest_dir].add(name.casefold())
        leaving[src.parent].add(src.name.casefold())
        moves.append(Move(src, dest_dir / name))
    return moves


def predict_empty_dirs(root: Path, moves: List[Move]) -> List[Path]:
    """Carpetas que quedarían vacías tras mover. Ordenadas de la más profunda
    a la menos profunda (el orden en que se pueden borrar).

    Una carpeta cuenta como vacía si no recibe archivos y todo lo que contiene
    se va: archivos que se mueven o subcarpetas que también quedan vacías.
    Cualquier otra cosa (un .DS_Store, una carpeta vacía que ya existía) la
    mantiene viva: criterio conservador a propósito.
    """
    active = [m for m in moves if m.dst]
    incoming = {m.dst.parent for m in active}
    leaving: Dict[Path, Set[str]] = defaultdict(set)
    candidates: Set[Path] = set()
    for m in active:
        leaving[m.src.parent].add(m.src.name)
        d = m.src.parent
        while d != root and root in d.parents:
            candidates.add(d)
            d = d.parent

    memo: Dict[Path, bool] = {}

    def ends_empty(d: Path) -> bool:
        if d in memo:
            return memo[d]
        result = d not in incoming
        if result:
            try:
                with os.scandir(d) as entries:
                    for e in entries:
                        child = Path(e.path)
                        if e.name in leaving[d]:
                            continue
                        if child in candidates and e.is_dir(follow_symlinks=False) and ends_empty(child):
                            continue
                        result = False
                        break
            except OSError:
                result = False
        memo[d] = result
        return result

    empty = [d for d in candidates if ends_empty(d)]
    return sorted(empty, key=lambda p: (-len(p.parts), natural_key(str(p))))


# --------------------------------------------------------------------------- #
# Ejecución
# --------------------------------------------------------------------------- #

def move_file(src: Path, dst: Path) -> None:
    # os.rename sobrescribe en POSIX: se verifica antes, jamás se pisa nada.
    if os.path.lexists(dst):
        raise FileExistsError(errno.EEXIST, "el destino ya existe", str(dst))
    try:
        os.rename(src, dst)
    except OSError as exc:
        if exc.errno != errno.EXDEV:
            raise
        shutil.move(str(src), str(dst))   # otra partición/disco: copia y borra


class MoveLog:
    """Log JSON Lines: una línea por operación, escrita al momento. Si el
    proceso se corta a la mitad, el log refleja exactamente lo que se hizo."""

    def __init__(self, path: Path, root: Path) -> None:
        self.path = path
        self._fh = open(path, "x", encoding="utf-8")
        self.write({"type": "header", "version": 1,
                    "created": datetime.now().isoformat(timespec="seconds"),
                    "root": str(root)})

    def write(self, record: dict) -> None:
        self._fh.write(json.dumps(record, ensure_ascii=False) + "\n")
        self._fh.flush()

    def close(self) -> None:
        self._fh.close()


def new_log_path(root: Path) -> Path:
    stamp = datetime.now().strftime("%Y%m%d-%H%M%S")
    path = root / f"{LOG_PREFIX}{stamp}.jsonl"
    n = 2
    while path.exists():
        path = root / f"{LOG_PREFIX}{stamp}-{n}.jsonl"
        n += 1
    return path


def apply_moves(moves: List[Move], to_remove: List[Path], root: Path,
                log: Optional[MoveLog]) -> Tuple[int, int, int]:
    """Devuelve (movidos, fallidos, carpetas borradas)."""
    moved = failed = removed = 0
    for m in moves:
        if m.dst is None:
            continue
        try:
            if log is None:   # deshacer: la carpeta original pudo haberse borrado
                m.dst.parent.mkdir(parents=True, exist_ok=True)
            move_file(m.src, m.dst)
        except OSError as exc:
            failed += 1
            fail(f"{rel(m.src, root)}: {exc.strerror or exc}")
            continue
        moved += 1
        if log:
            log.write({"type": "move", "src": str(m.src), "dst": str(m.dst)})
    for d in to_remove:
        try:
            os.rmdir(d)   # solo funciona si está vacía: nunca borra contenido
        except OSError:
            continue
        removed += 1
        if log:
            log.write({"type": "rmdir", "path": str(d)})
    return moved, failed, removed


def load_undo(log_file: Path) -> Tuple[Path, List[Move]]:
    """Lee el log y arma el plan inverso, simulando el estado paso a paso para
    que las cadenas (A/x -> x, A/B/x -> A/x) no se marquen como conflicto."""
    root: Optional[Path] = None
    steps: List[Tuple[Path, Path]] = []
    with open(log_file, encoding="utf-8") as fh:
        for line in fh:
            if not line.strip():
                continue
            rec = json.loads(line)
            if rec.get("type") == "header":
                root = Path(rec["root"])
            elif rec.get("type") == "move":
                steps.append((Path(rec["src"]), Path(rec["dst"])))

    vacated: Set[Path] = set()
    filled: Set[Path] = set()

    def exists(p: Path) -> bool:
        return p in filled or (os.path.lexists(p) and p not in vacated)

    plan: List[Move] = []
    for original, current in reversed(steps):
        if not exists(current):
            plan.append(Move(current, None, "ya no está donde se movió"))
        elif exists(original):
            plan.append(Move(current, None, f"ya hay algo en {original}"))
        else:
            vacated.add(current)
            filled.discard(current)
            filled.add(original)
            vacated.discard(original)
            plan.append(Move(current, original))
    return root or log_file.parent, plan


# --------------------------------------------------------------------------- #
# Presentación
# --------------------------------------------------------------------------- #

def print_plan(moves: List[Move], root: Path, flatten: bool) -> None:
    groups: Dict[Path, List[Move]] = defaultdict(list)
    for m in moves:
        groups[m.src.parent].append(m)
    for src_dir in sorted(groups, key=lambda p: natural_key(str(p.relative_to(root)))):
        items = sorted(groups[src_dir], key=lambda m: natural_key(m.src.name))
        dest = destination_dir(items[0].src, root, flatten)
        print(style(f"{rel(src_dir, root)}/", BOLD) + style("  →  ", CYAN)
              + style(f"{rel(dest, root).rstrip('/')}/", BOLD))
        width = min(max(len(m.src.name) for m in items), 70)
        for m in items:
            if m.dst:
                print(f"  {m.src.name:<{width}}  {style('→', CYAN)}  {m.dst.name}")
            else:
                print(style(f"  {m.src.name:<{width}}  ✖  no se mueve: {m.reason}", RED))
        print()


def print_undo_plan(moves: List[Move], root: Path) -> None:
    width = min(max(len(rel(m.src, root)) for m in moves), 80)
    for m in moves:
        if m.dst:
            print(f"  {rel(m.src, root):<{width}}  {style('→', CYAN)}  {rel(m.dst, root)}")
        else:
            print(style(f"  {rel(m.src, root):<{width}}  ✖  {m.reason}", RED))
    print()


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


def positive(value: str) -> int:
    n = int(value)
    if n < 1:
        raise argparse.ArgumentTypeError("debe ser >= 1")
    return n


def parse_args(argv: Optional[List[str]] = None) -> argparse.Namespace:
    p = argparse.ArgumentParser(description=__doc__,
                                formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument("ruta", nargs="?", default=".", type=Path,
                   help="directorio raíz (por defecto, el actual)")

    mode = p.add_mutually_exclusive_group()
    mode.add_argument("--dry-run", "--preview", action="store_true",
                      help="solo muestra el plan (comportamiento por defecto)")
    mode.add_argument("--apply", action="store_true", help="aplica los cambios")
    p.add_argument("-y", "--yes", action="store_true", help="con --apply, no pide confirmación")

    p.add_argument("--flatten", action="store_true",
                   help="mueve todo directamente a la raíz en vez de subir un solo nivel")
    p.add_argument("--max-depth", type=positive, metavar="N",
                   help="solo revisa subcarpetas hasta N niveles bajo la raíz (1 = hijas directas)")
    p.add_argument("--conflict", choices=("skip", "suffix"), default="skip",
                   help="qué hacer si el nombre ya existe en el destino (por defecto: skip)")
    p.add_argument("--prefix", action="store_true",
                   help="antepone el nombre de la carpeta de origen a cada archivo movido")
    p.add_argument("--sep", default=" - ", metavar="TEXTO",
                   help="separador para --prefix (por defecto: ' - ')")
    p.add_argument("--remove-empty", action="store_true",
                   help="borra las carpetas que queden vacías después de mover")
    p.add_argument("--ext", type=parse_exts, metavar="EXT[,EXT...]",
                   help="solo mueve archivos con estas extensiones (por defecto: todos)")
    p.add_argument("--hidden", action="store_true",
                   help="incluye archivos y carpetas ocultos (los que empiezan con '.')")
    p.add_argument("--undo", type=Path, metavar="LOG",
                   help="revierte un --apply anterior usando su log .jsonl")
    return p.parse_args(argv)


def run_undo(args: argparse.Namespace) -> int:
    log_file = args.undo.expanduser().resolve()
    try:
        root, plan = load_undo(log_file)
    except (OSError, ValueError, KeyError, TypeError) as exc:
        fail(f"No se pudo leer el log {log_file}: {exc}")
        return 1
    print(style(f"Deshacer con: {log_file}", BOLD))
    print(style(f"Raíz: {root}", DIM) + "\n")
    if not plan:
        print("El log no tiene movimientos.")
        return 0
    print_undo_plan(plan, root)
    ok = [m for m in plan if m.dst]
    blocked = len(plan) - len(ok)
    line = f"Resumen: {len(ok)} archivo(s) por regresar a su lugar"
    if blocked:
        line += style(f", {blocked} con conflicto", RED)
    print(style(line, BOLD))
    if not args.apply:
        print(style("Dry-run: no se modificó nada. Agrega --apply para aplicar.", CYAN))
        return 1 if blocked else 0
    if not ok:
        print("Nada que revertir.")
        return 1
    if not args.yes and not confirm(f"¿Regresar {len(ok)} archivo(s)?"):
        print("Cancelado. No se modificó nada.")
        return 1
    moved, failed, _ = apply_moves(plan, [], root, log=None)
    print(style(f"Listo: {moved} archivo(s) regresado(s).", GREEN if not failed else YELLOW))
    return 1 if (failed or blocked) else 0


def main(argv: Optional[List[str]] = None) -> int:
    args = parse_args(argv)
    if args.undo:
        return run_undo(args)

    root = args.ruta.expanduser().resolve()
    if not root.is_dir():
        fail(f"No es un directorio: {root}")
        return 2

    files, links, errors = scan(root, args.hidden, args.ext, args.max_depth)
    mode = "todo a la raíz (--flatten)" if args.flatten else "un nivel arriba"
    print(style(f"Raíz: {root}", BOLD) + style(f"  (modo: {mode})", DIM) + "\n")
    for err in errors:
        warn(err)
    if not files:
        print("No hay archivos en subdirectorios que mover.")
        return 1 if errors else 0

    moves = build_plan(root, files, args.flatten, args.prefix, args.sep, args.conflict)
    empty_dirs = predict_empty_dirs(root, moves)
    print_plan(moves, root, args.flatten)

    to_move = [m for m in moves if m.dst]
    skipped = len(moves) - len(to_move)
    if empty_dirs:
        action = "Se borrarán" if args.remove_empty else "Quedarían vacías"
        print(style(f"{action} {len(empty_dirs)} carpeta(s):", YELLOW))
        for d in empty_dirs:
            print(style(f"  {rel(d, root)}/", YELLOW))
        if not args.remove_empty:
            print(style("  (agrega --remove-empty para borrarlas)", DIM))
        print()

    line = f"Resumen: {len(to_move)} archivo(s) por mover"
    if skipped:
        line += style(f", {skipped} no se mueven por choque de nombres", RED)
    if links:
        line += style(f", {links} enlace(s) simbólico(s) ignorado(s)", DIM)
    print(style(line, BOLD))

    if not args.apply:
        if skipped and not args.prefix and args.conflict == "skip":
            print(style("Tip: --prefix o --conflict suffix resuelven los choques.", DIM))
        print(style("Dry-run: no se modificó nada. Agrega --apply para aplicar.", CYAN))
        return 1 if (skipped or errors) else 0
    if not to_move:
        print("Nada que mover.")
        return 1 if skipped else 0
    if not args.yes and not confirm(f"¿Mover {len(to_move)} archivo(s)?"):
        print("Cancelado. No se modificó nada.")
        return 1

    log_path = new_log_path(root)
    print(style(f"Log: {log_path}", DIM))
    log = MoveLog(log_path, root)
    try:
        moved, failed, removed = apply_moves(
            moves, empty_dirs if args.remove_empty else [], root, log)
    finally:
        log.close()

    summary = f"Listo: {moved} archivo(s) movido(s)"
    if removed:
        summary += f", {removed} carpeta(s) vacía(s) borrada(s)"
    print(style(summary + ".", GREEN if not failed else YELLOW)
          + (style(f" {failed} fallaron.", RED) if failed else ""))
    print("Para deshacer:")
    print(style(f"  python3 {shlex.quote(sys.argv[0])} --undo {shlex.quote(str(log_path))} --apply", DIM))
    return 1 if (failed or skipped) else 0


if __name__ == "__main__":
    try:
        sys.exit(main())
    except KeyboardInterrupt:
        print("\nInterrumpido. Lo que alcanzó a moverse quedó registrado en el log;"
              " usa --undo LOG para revertirlo.", file=sys.stderr)
        sys.exit(130)