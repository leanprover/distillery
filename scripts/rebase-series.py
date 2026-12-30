#!/usr/bin/env python3
"""Rewrite every patch of `patches/vcgen/series` onto a changed translation table.

`scripts/rebase-series.py <rev>` takes the translation of `scripts/sync-vcgen.py` at the commit
`<rev>` as the old translation, and the patches of `<rev>` as patches against it. The old
trees are the old translation with the first `k` patches applied. The script rebuilds them on the
current translation one patch at a time: the change of patch `k` between the old trees `k - 1` and
`k` merges into the new tree `k - 1` by `git merge-file`. An old tree without the line `module`
first gets the module header of `T2`: the line `module`, the section after the imports, and the
imports of the new tree `k - 1`. An import that only the old tree has becomes `public import M`. In a
module of `META_MODULES`, the imports follow the rule of `T2`. The patch is rewritten as the difference
between the new trees `k - 1` and `k`.

A conflict in which the new tree only adds the modifier `public` or `meta` to lines of the old
tree resolves: the lines of the patch get the same modifier at the same place. If a merge has
another conflict, the script writes the new tree with the conflict markers to the
directory `rebase-conflict/`, names the patch, and stops. Resolve the conflict in that tree, then
run `scripts/rebase-series.py <rev> --resume` to take the resolved tree as the new tree `k`.

Usage: `scripts/rebase-series.py <rev> [--resume]`, then `scripts/sync-vcgen.py` and
`scripts/sync-vcgen.py --check`.
"""
import importlib.util
import pathlib
import re
import shutil
import subprocess
import sys
import tempfile

sys.path.insert(0, str(pathlib.Path(__file__).resolve().parent))
sync = __import__("sync-vcgen")

ROOT = sync.ROOT
PATCHES = sync.PATCHES
REL = pathlib.Path("Distillery") / "Tactic" / "Distill"
CONFLICT = ROOT / "rebase-conflict"


def old_sync(rev: str, tmp: pathlib.Path):
    path = tmp / "old_sync.py"
    path.write_text(subprocess.run(["git", "show", f"{rev}:scripts/sync-vcgen.py"], cwd=ROOT,
                                   check=True, capture_output=True, text=True).stdout)
    spec = importlib.util.spec_from_file_location("old_sync", path)
    mod = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(mod)
    mod.ROOT = ROOT
    return mod


def lift(old: str, new_base: str, mod: str) -> str:
    # The module header of the current translation, on an old tree without one.
    if re.search(r"^module$", old, re.M):
        return old
    meta = mod in sync.META_MODULES
    known = {m.group(2): m.group(0) for m in
             re.finditer(r"^((?:public )?(?:meta )?import )(\S+)$", new_base, re.M)}
    default = "public meta import " if meta else "public import "
    old = re.sub(r"^import (\S+)$", lambda m: known.get(m.group(1), default + m.group(1)), old,
                 flags=re.M)
    if meta:
        old = sync.meta_imports(old)
    first = sync.IMPORT_LINE.search(old).start()
    if re.search(r"^module$", new_base, re.M):
        old = old[:first - 1] + "module\n" + old[first - 1:]
    pos = sync.header_end(old)
    section = "public meta section" if meta else "public section"
    return old[:pos] + "\n" + section + "\n" + old[pos:]


def patch(root: pathlib.Path, text: str) -> None:
    subprocess.run(["patch", "--quiet", "--no-backup-if-mismatch", "-p1", "-d", str(root)],
                   input=text, text=True, check=True)


def old_patch(rev: str, name: str) -> str:
    return subprocess.run(["git", "show", f"{rev}:patches/vcgen/{name}"], cwd=ROOT, check=True,
                          capture_output=True, text=True).stdout


def insertion(base: str, ours: str) -> tuple[int, str] | None:
    # `ours` is `base` with one modifier `public ` or `meta ` inserted.
    for word in ("public ", "meta "):
        for i in range(len(base) + 1):
            if ours == base[:i] + word + base[i:]:
                return i, word
    return None


def resolve(text: str) -> tuple[str, int]:
    # A conflict resolves if the new side only adds modifiers to the old lines: the patch side gets
    # the same modifiers at the same places.
    block = re.compile(r"^<<<<<<< new\n(.*?)^\|\|\|\|\|\|\| old\n(.*?)^=======\n(.*?)^>>>>>>> .*?\n",
                       re.M | re.S)
    left = 0

    def fix(m: re.Match) -> str:
        nonlocal left
        ours, base, theirs = (m.group(i).splitlines(keepends=True) for i in (1, 2, 3))
        if len(ours) != len(base):
            left += 1
            return m.group(0)
        edits = []
        for o, b in zip(ours, base):
            if o != b:
                ins = insertion(b, o)
                if ins is None:
                    left += 1
                    return m.group(0)
                edits.append((b, ins))
        out = []
        for t in theirs:
            for b, (i, word) in edits:
                if t[:i] == b[:i] and t[i:].split(" ")[0] == b[i:].split(" ")[0]:
                    t = t[:i] + word + t[i:]
                    break
            out.append(t)
        return "".join(out)

    return block.sub(fix, text), left


def diff(cwd: pathlib.Path) -> str:
    text = ""
    for mod in sync.GENERATED:
        rel = REL / f"{mod}.lean"
        out = subprocess.run(["diff", "-uN", f"a/{rel}", f"b/{rel}"],
                             capture_output=True, text=True, cwd=cwd).stdout
        if out:
            text += f"diff -ruN a/{rel} b/{rel}\n" + out
    return text


def main() -> None:
    args = sys.argv[1:]
    if len(args) not in (1, 2) or args[1:] not in ([], ["--resume"]):
        sys.exit(__doc__)
    rev, resume = args[0], args[1:] == ["--resume"]
    series = subprocess.run(["git", "show", f"{rev}:patches/vcgen/series"], cwd=ROOT, check=True,
                            capture_output=True, text=True).stdout.split()
    with tempfile.TemporaryDirectory() as tmp:
        tmp = pathlib.Path(tmp)
        old = old_sync(rev, tmp)
        old_base, old_next, new_base, new_next = (tmp / d for d in ("o", "p", "a", "b"))
        (old_base / REL).mkdir(parents=True)
        old.generate(old_base / REL, patches=False)
        (new_base / REL).mkdir(parents=True)
        sync.generate(new_base / REL, patches=False)
        # A module that only one translation generates has no change of a patch to merge.
        generated = [m for m in sync.GENERATED if m in old.GENERATED]
        for name in series:
            shutil.copytree(old_base, old_next)
            patch(old_next, old_patch(rev, name))
            if resume and (CONFLICT / ".patch").read_text() != name:
                patch(new_base, (PATCHES / name).read_text())
            else:
                if resume:
                    shutil.copytree(CONFLICT, new_next)
                    (new_next / ".patch").unlink()
                    shutil.rmtree(CONFLICT)
                    resume = False
                else:
                    shutil.copytree(new_base, new_next)
                    clean = True
                    for mod in generated:
                        rel = REL / f"{mod}.lean"
                        new = (new_base / rel).read_text()
                        for d in (old_base, old_next):
                            (tmp / "lifted" / d.name / rel).parent.mkdir(parents=True, exist_ok=True)
                            (tmp / "lifted" / d.name / rel).write_text(lift((d / rel).read_text(), new, mod))
                        subprocess.run(["git", "merge-file", "--diff3", "-L", "new", "-L", "old",
                                        "-L", name, str(new_next / rel),
                                        str(tmp / "lifted" / old_base.name / rel),
                                        str(tmp / "lifted" / old_next.name / rel)], capture_output=True)
                        text, left = resolve((new_next / rel).read_text())
                        (new_next / rel).write_text(text)
                        if left:
                            clean = False
                            print(f"rebase-series: {name} conflicts in {rel}")
                    if not clean:
                        if CONFLICT.exists():
                            shutil.rmtree(CONFLICT)
                        shutil.copytree(new_next, CONFLICT)
                        (CONFLICT / ".patch").write_text(name)
                        sys.exit(f"rebase-series: resolve {CONFLICT} and run with --resume")
                (PATCHES / name).write_text(diff(tmp))
                print(f"rewrote {name}")
                shutil.rmtree(new_base)
                new_next.rename(new_base)
            if new_next.exists():
                shutil.rmtree(new_next)
            shutil.rmtree(old_base)
            old_next.rename(old_base)


if __name__ == "__main__":
    main()
