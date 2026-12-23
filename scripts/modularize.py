#!/usr/bin/env python3
"""Make each hand-written module of `Distillery/` a module of the module system.

The script rewrites the header of each file of `Distillery/` and of `Distillery.lean` that does not
start with `module`, and the imports of each module of `META`. It leaves the other files as they
are. The generated modules of `scripts/sync-vcgen.py` are not hand-written, and the script skips
them.

* A file starts with `module`.
* An import `import M` becomes `public import M`. In a module of `META`, an import of a module `M`
  of `Distillery` becomes `public import M` followed by `public meta import M`, and every other
  import becomes `public meta import M`. A client of a module of `META` elaborates against the
  declarations of the library and of the engine.
* After the imports and the module doc, `public section` opens the declarations. In a module of
  `META`, the section is `public meta section`.

The modules of `META` hold only code that runs at elaboration time: the elaborators, delaborators
and simprocs that an attribute registers, and `run_meta`.

Each directory `Distillery/X/` has the collecting module `Distillery/X.lean`. Its imports are
exactly `public import` of each module `Distillery/X/Y.lean`. `Distillery.lean` is the collecting
module of `Distillery/`.

Usage: `scripts/modularize.py` rewrites the files. `scripts/modularize.py --check` fails if a file
does not start with `module`, if the imports of a module of `META` differ from the rule, or if the
imports of a collecting module differ from the rule.
"""

import pathlib
import re
import sys

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sync = __import__("sync-vcgen")

ROOT = sync.ROOT
GENERATED = {sync.OUT / f"{mod}.lean" for mod in sync.GENERATED}

META = {
    "Distillery/Delab.lean",
    "Distillery/FixLoop/Delab.lean",
    "Distillery/Tactic/Distill/SetsInit.lean",
    "Distillery/Tactic/Distill/SymSimpVariant.lean",
    "Distillery/Tactic/Distill/Command.lean",
    "Distillery/Tactic/Distill/Congr.lean",
}

IMPORT = re.compile(r"^import ", re.M)
ANY_IMPORT = re.compile(r"^(?:public |meta )*import .*$", re.M)


def files() -> list[pathlib.Path]:
    out = sorted((ROOT / "Distillery").rglob("*.lean")) + [ROOT / "Distillery.lean"]
    return [p for p in out if p not in GENERATED]


def module_name(p: pathlib.Path) -> str:
    return ".".join(p.relative_to(ROOT).with_suffix("").parts)


def collector_errors() -> list[str]:
    errors = []
    for d in [ROOT / "Distillery"] + sorted(p for p in (ROOT / "Distillery").rglob("*") if p.is_dir()):
        rel = f"{d.relative_to(ROOT)}/"
        c = d.with_suffix(".lean")
        if not c.exists():
            errors.append(f"{rel} has no collecting module {c.relative_to(ROOT)}")
            continue
        want = [f"public import {module_name(p)}" for p in sorted(d.glob("*.lean"))]
        have = ANY_IMPORT.findall(c.read_text())
        for i in want:
            if i not in have:
                errors.append(f"the collecting module {c.relative_to(ROOT)} of {rel} misses `{i}`")
        for i in have:
            if i not in want:
                errors.append(f"the collecting module {c.relative_to(ROOT)} of {rel} has the extra import `{i}`")
    return errors


def header_end(text: str) -> int:
    pos = 0
    for m in re.finditer(r"^(?:public |meta )*import .*\n", text, re.M):
        pos = m.end()
    rest = text[pos:]
    m = re.match(r"\s*/-!.*?-/\n", rest, re.S)
    if m:
        pos += m.end()
    return pos


def convert(text: str, meta: bool) -> str:
    text = sync.meta_imports(text) if meta else IMPORT.sub("public import ", text)
    pos = header_end(text)
    section = "public meta section" if meta else "public section"
    head, body = text[:pos], text[pos:]
    if head and not head.endswith("\n\n"):
        head += "\n"
    return "module\n\n" + head + section + "\n" + ("\n" if body.strip() else "") + body.lstrip("\n")


def main() -> None:
    args = sys.argv[1:]
    if args not in ([], ["--check"]):
        sys.exit(__doc__)
    todo = [p for p in files() if not p.read_text().startswith("module\n")]
    imports = [p for p in files() if p not in todo and str(p.relative_to(ROOT)) in META
               and sync.meta_imports(p.read_text()) != p.read_text()]
    if args == ["--check"]:
        collectors = collector_errors()
        for p in todo:
            print(f"{p.relative_to(ROOT)} is not a module")
        for p in imports:
            print(f"{p.relative_to(ROOT)} has imports that differ from the rule of `META`")
        for e in collectors:
            print(e)
        sys.exit(1 if todo or imports or collectors else 0)
    for p in todo:
        rel = str(p.relative_to(ROOT))
        p.write_text(convert(p.read_text(), rel in META))
        print(f"converted {rel}")
    for p in imports:
        p.write_text(sync.meta_imports(p.read_text()))
        print(f"rewrote the imports of {p.relative_to(ROOT)}")


if __name__ == "__main__":
    main()
