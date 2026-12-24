#!/usr/bin/env python3
"""Check that the hand-written files of `Distillery/` follow the rules of the module system.

* Each hand-written file of `Distillery/` and `Distillery.lean` starts with `module`. The generated
  modules of `scripts/sync-vcgen.py` are not hand-written, and the script skips them.
* In a module of `META`, an import of a module `M` of `Distillery` is `public import M` followed by
  `public meta import M`, and every other import is `public meta import M`. The modules of `META`
  hold only code that runs at elaboration time: the elaborators, delaborators and simprocs that an
  attribute registers, and `run_meta`.
* Each directory `Distillery/X/` has the collecting module `Distillery/X.lean`. Its imports are
  exactly `public import` of each module `Distillery/X/Y.lean`. `Distillery.lean` is the collecting
  module of `Distillery/`.

The script prints each violation and fails if there is one. Core's `script/Modulize.lean` converts a
file to a module.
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


def main() -> None:
    if sys.argv[1:]:
        sys.exit(__doc__)
    errors = [f"{p.relative_to(ROOT)} is not a module"
              for p in files() if not p.read_text().startswith("module\n")]
    errors += [f"{p.relative_to(ROOT)} has imports that differ from the rule of `META`"
               for p in files() if str(p.relative_to(ROOT)) in META
               and sync.meta_imports(p.read_text()) != p.read_text()]
    errors += collector_errors()
    for e in errors:
        print(e)
    sys.exit(1 if errors else 0)


if __name__ == "__main__":
    main()
