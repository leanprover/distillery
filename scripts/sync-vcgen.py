#!/usr/bin/env python3
"""Regenerate the generated modules of `Distillery/Tactic/Distill/` from the pinned toolchain.

Each generated module is copied from the toolchain, rewritten by the translation table (`T1` to
`T7` of `dev/vcgen-fork.md`), and then patched by `patches/vcgen/series`. The modules of `MODULES`
derive from the `vcgen` sources `Lean/Elab/Tactic/VCGen/<mod>.lean`. `Frontend` also receives the
`vcgen` syntax of `Std/WP/Tactic.lean`. `Vendor/SymUnify` derives from the declarations of
`UNIFIER_SOURCES`, and each module of `COPIES` from the declarations that it lists.

Usage: `scripts/sync-vcgen.py` writes the tree. `scripts/sync-vcgen.py --check` fails if the
committed tree differs from the regenerated one. `scripts/sync-vcgen.py --raw <dir>` writes the
translation without the patches to `<dir>`. Any other argument prints this text and changes nothing.
"""

import pathlib
import re
import subprocess
import sys
import tempfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "Distillery" / "Tactic" / "Distill"
PATCHES = ROOT / "patches" / "vcgen"

# Translated modules of `Lean/Elab/Tactic/VCGen/`, in import order.
MODULES = ["SpecDB", "RuleConstruction", "RuleCache", "JoinPoint", "Solve", "Driver", "Frontend"]

# The unifier and the declarations that it copies, in this order.
UNIFIER = "Vendor/SymUnify"
UNIFIER_SOURCES = [
    ("Lean/Meta/Sym/Pattern.lean", [
        "uvarPrefix", "Pattern.isInstance", "isUVar", "isUVar?", "UnifyM.Context", "UnifyM.State",
        "UnifyM", "pushPending", "pushLevelPending", "pushInstPending", "pushCheckTypePending",
        "assignExprIfUnassigned", "assignExpr", "assignLevel", "hasAssignedUVars",
        "hasUnassignedUVars", "substAssignedUVars", "substAssignedUVarsAndNormalize",
        "tryApproxSelfMax", "decLevel?", "hasUVar", "tryPostponeMaxCnstr", "processLevelCore",
        "processLevel", "processLevels", "processDelayedLevels", "isAssignedMVar",
        "isQuasiOffsetCnstr", "instantiateLetsS", "instantiateLets", "process",
        "tryAssignLevelMVar", "substAssignedMVarsAndNormalize", "isLevelDefEqS",
        "isLevelDefEqListS", "DefEqM.Context", "DefEqM.State", "DefEqM", "isDefEqMain",
        "DefEqM.run", "noPending", "instantiateLevelParamsS", "MkPreResultResult",
        "isDefEqTypes'", "mkPreResult", "processPendingLevel", "processPendingInst",
        "processPendingExpr", "processPending", "UnifyM.run", "mkResult",
        "instantiateNewMVarTypes", "main", "Pattern.unify?"]),
    ("Lean/Meta/Sym/Apply.lean", ["mkValue", "getNewGoal?", "collectNewGoals", "BackwardRule.apply"]),
    ("Lean/Elab/Tactic/VCGen/Util.lean", ["Lean.Meta.Sym.BackwardRule.applyChecked"]),
]

# The modules of the names that `T6` qualifies.
UNIFIER_IMPORTS = ["Lean.Meta.Sym.InferType", "Lean.Meta.Sym.Offset"]

# The source of the syntax of `Frontend`, and its declarations.
SYNTAX_SOURCE = ("Std/WP/Tactic.lean", ["vcgen"])

# The modules that copy single declarations of a source file, with their imports.
COPIES = {
    "Vendor/SpecAttr": (
        ["Lean.Elab.Tactic.VCGen.Context", "Distillery.Refinement"],
        [("Lean/Elab/Tactic/Do/Attr.lean", [
            "tripleToWpProof?", "progArgIdx?", "selectProg", "mkSpecPatternFromExpr",
            "mkSpecTheorem", "mkSpecTheoremFromConst", "mkSpecTheoremFromLocal",
            "mkSpecTheoremFromStx"])]),
    "Vendor/Util": (
        ["Distillery.Tactic.Distill.Shim", "Lean.Elab.Tactic.VCGen.Entails",
         "Lean.Meta.Sym.InferType"],
        [("Lean/Elab/Tactic/VCGen/Context.lean", ["Scope.collectLocalSpecs"]),
         ("Lean/Elab/Tactic/VCGen/Entails.lean", ["unfoldTriple", "reduceTopAppliedPre?"])]),
}

GENERATED = MODULES + [UNIFIER] + list(COPIES)

NAME_RULES = [
    # T1. Names. A public declaration in `_root_` is core's, and the translation drops it.
    (r"(?s)^/--(?:(?!-/).)*?-/\npublic def _root_\..*?\n\n", ""),
    (r"^namespace Lean\.Elab\.Tactic\.VCGen$",
     "namespace Distillery.Tactic.Distill\n\nopen Lean.Elab.Tactic.VCGen"),
    (r"^end Lean\.Elab\.Tactic\.VCGen$", "end Distillery.Tactic.Distill"),
    (r"^open Lean\.Elab\.Tactic\.Do in$", "open Lean.Elab.Tactic.Do hiding VCGenM in"),
    (r"\(ctx : Context\)", "(ctx : Lean.Elab.Tactic.VCGen.Context)"),
    (r"\binitState : State\b", "initState : Lean.Elab.Tactic.VCGen.State"),
    (r"^def (simpJoinTerm|mkJoinEq) \(scope : Scope\)",
     r"def \1 (scope : Lean.Elab.Tactic.VCGen.Scope)"),
]
HEADER_RULES = [
    # T2. Module headers. The rest of `T2` is `module_section`.
    (r"^prelude\n", ""),
]
# The modules whose declarations run at elaboration time only.
META_MODULES = ["Frontend"]
GOAL_RULES = [
    # T3. Goal metadata.
    (r"(?<!VCGen\.)\bWPApp\b", "WRPApp"),
    (r"\bisWPApp\?", "isWRPApp?"),
    (r"info\.args\.take 7", "info.lemmaPrefix"),
    (r"\.set! 7 ", ".set! WRPApp.progIdx "),
    (r"getArg! 7", "getArg! WRPApp.progIdx"),
    (r"setAppArg rhs 7 ", "setAppArg rhs WRPApp.progIdx "),
    (r"simpWPArgs 7 8\b", "simpWPArgs WRPApp.progIdx (WRPApp.progIdx + 1)"),
    # T4. Lemmas.
    (r"``Std\.WP\.Triple\.intro\b", "``Distillery.Refinement.intro"),
    (r"``Triple\b", "``Distillery.Refinement"),
    (r"\bunfoldTriple\b", "unfoldRefinement"),
    (r"``WP\.wp_mono_post_le\b", "``Distillery.wrp_mono_post_le"),
    (r"``WP\.wp_mono_epost_le\b", "``Distillery.wrp_mono_erel_le"),
    (r"``WP\.wp_mono_bot_le\b", "``Distillery.wrp_mono_bot_le"),
    (r"``Std\.WP\.wp_le_wp_of_eq\b", "``Distillery.wrp_le_wrp_of_eq"),
    (r"\btripleToWpProof\?", "refinementToWrpProof?"),
    (r"`Triple` or `⊑ wp`", "`Refinement` or `⊑ wrp`"),
    (r"\bspecThm\.instantiate\b", "SpecAttr.SpecTheorem.instantiate specThm"),
]
RULES = NAME_RULES + HEADER_RULES + GOAL_RULES

# T5. The frontend and its syntax.
FRONTEND_RULES = [
    (r"\bregister_builtin_option\b", "register_option"),
    (r"^@\[builtin_tactic Lean\.Parser\.Tactic\.vcgen\]$", "@[tactic distillTac]"),
    (r"^@\[builtin_grind_tactic Lean\.Parser\.Tactic\.Grind\.vcgen\]$",
     "@[grind_tactic Grind.distillTac]"),
    (r"\b(evalSym|elab)VCGen", r"\1Distill"),
    (r"\| vcgen%", "| distill%"),
    (r"elaborator := `mvcgen\b", "elaborator := `distill"),
    (r"\bvcgenSimpExt\b", "distillSimpExt"),
    (r"\bgetRIntros\b", "getDistillRIntros"),
    (r"\bgetSpecTheorems\b", "getDistillSpecTheorems"),
    (r"(?<=: )Context\b", "Lean.Elab.Tactic.VCGen.Context"),
    (r"\(Context ×", "(Lean.Elab.Tactic.VCGen.Context ×"),
    (r"^((?:public )?(?:meta )?import )Lean\.Elab\.Tactic\.VCGen\.SimpAttr$",
     r"\1Lean.Elab.Tactic.VCGen.SimpAttr\n\1Distillery.Tactic.Distill.SetsInit"),
]
SYNTAX_RULES = [
    (r"^namespace Lean\.Parser\n\nnamespace Tactic\n\n", ""),
    (r"^end Tactic\n\nend Lean\.Parser\n", ""),
    (r"\(name := vcgen\)", "(name := distillTac)"),
]
VCGEN_NAME = re.compile(r"(?<![.\w])vcgen\b")
STRING = re.compile(r'"(?:[^"\\\n]|\\.|\\\n)*"')

# T6. The unifier.
UNIFIER_RULES = [
    (r"^namespace Lean\.Meta\.Sym$", "namespace Distillery.Tactic.Distill.SymUnify\nopen Lean Meta Sym"),
    (r"^end Lean\.Meta\.Sym$", "end Distillery.Tactic.Distill.SymUnify"),
    (r"(?<![.\w])(isOffset\?|inferType) ", r"Sym.\1 "),
    (r"\bpattern\.isInstance ", "Pattern.isInstance pattern "),
    (r"\brule\.pattern\.unify\? ", "Pattern.unify? rule.pattern "),
    (r"← rule\.apply (\S+)", r"← BackwardRule.apply \1 rule"),
    (r"(?s)^(/--(?:(?!-/).)*?-/\n)(public )?def Lean\.Meta\.Sym\.BackwardRule\.applyChecked\b",
     r"open Lean.Elab.Tactic.VCGen in\n\1\2def BackwardRule.applyChecked"),
]

# T7. The copied declarations.
COPY_RULES = [
    (r"^private ", ""),
    (r"\(← read\)\.backwardRules\.tripleIntro\b", "(← refinementIntroRule)"),
    (r"``Triple\.le_wp\b", "``Distillery.Refinement.le_wrp"),
    (r"``Triple 11\b", "``Distillery.Refinement 23"),
    (r"``wp\b", "``Distillery.wrp"),
    (r"^def tripleToWpProof\?", "def refinementToWrpProof?"),
    (r"== `x then", "== `c then"),
    (r"invalid 'spec'", "invalid 'distill'"),
]

# Imports of a translated sibling import the translated module as well as the original.
SIBLING_IMPORT = re.compile(r"^((?:public )?(?:meta )?import )Lean\.Elab\.Tactic\.VCGen\.(\w+)$", re.M)
IMPORT_LINE = re.compile(r"^(?:public )?(?:meta )?import .*\n", re.M)

# A command starts in column 0 after a blank line, outside of a comment.
CONTINUATION = re.compile(r"^(where\b|\||deriving\b|termination_by\b|decreasing_by\b)")
DECL_NAME = re.compile(
    r"^(?:@\[[^\]]*\]\s*)?(?:(?:public|private|protected|partial|unsafe|noncomputable|meta) )*"
    r"(?:(?:def|abbrev|structure|inductive|opaque|theorem|instance|class) ([^\s(:]+)"
    r"|syntax \(name := ([^)\s]+)\)|declare_syntax_cat (\S+))", re.M)
SCOPE = re.compile(r"^(namespace|end|section) ?(\S*)\s*$")


def header_end(text: str) -> int:
    # The offset after the imports and the module doc that follows them.
    pos = 0
    for m in IMPORT_LINE.finditer(text):
        pos = m.end()
    m = re.match(r"\s*/-!.*?-/\n", text[pos:], re.S)
    return pos + m.end() if m else pos


def meta_imports(text: str) -> str:
    # T2. The imports of a module that runs at elaboration time only. A client of the module
    # elaborates against the declarations of each imported module of `Distillery`.
    def pair(m: re.Match) -> str:
        mod = m.group(1) or m.group(2)
        if mod.startswith("Distillery."):
            return f"public import {mod}\npublic meta import {mod}"
        return f"public meta import {mod}"
    return re.sub(r"^(?:public import (\S+)\npublic meta import \1"
                  r"|(?:public )?(?:meta )?import (\S+))$", pair, text, flags=re.M)


def module_section(text: str, meta: bool) -> str:
    # T2. Every declaration is public. A module of `META_MODULES` runs at elaboration time only.
    if meta:
        text = meta_imports(text)
    pos = header_end(text)
    section = "public meta section" if meta else "public section"
    return text[:pos] + "\n" + section + "\n" + text[pos:]


def apply_rules(rules, text: str) -> str:
    for pat, rep in rules:
        text = re.sub(pat, rep, text, flags=re.M)
    return text


def commands(text: str) -> list[tuple[str | None, str]]:
    out: list[list[str]] = []
    depth = 0
    blank = True
    for line in text.splitlines(keepends=True):
        starts = (depth == 0 and blank and line[:1] not in ("", " ", "\t", "\n")
                  and not CONTINUATION.match(line))
        if starts or not out:
            out.append([])
        out[-1].append(line)
        depth += len(re.findall(r"/-", line)) - len(re.findall(r"-/", line))
        blank = line.strip() == ""
    result = []
    for lines in out:
        cmd = "".join(lines)
        body = re.sub(r"(?s)/-.*?-/", "", cmd)
        m = DECL_NAME.search(body)
        result.append((next(g for g in m.groups() if g) if m else None, cmd))
    return result


def select(text: str, names: list[str], scopes: bool = False) -> str:
    cmds = [(n, c) for n, c in commands(text)
            if n in names or (scopes and n is None and SCOPE.match(c.strip() + "\n"))]
    missing = set(names) - {n for n, _ in cmds}
    if missing:
        sys.exit(f"sync-vcgen: the toolchain has no declaration {sorted(missing)}")
    changed = True
    while changed:
        changed = False
        for i in range(len(cmds) - 1):
            a, b = SCOPE.match(cmds[i][1].strip() + "\n"), SCOPE.match(cmds[i + 1][1].strip() + "\n")
            if (cmds[i][0] is None and cmds[i + 1][0] is None and a and b
                    and a.group(1) in ("namespace", "section") and b.group(1) == "end"):
                del cmds[i:i + 2]
                changed = True
                break
    return "".join(c for _, c in cmds)


def toolchain_src() -> pathlib.Path:
    prefix = subprocess.run(["lean", "--print-prefix"], cwd=ROOT, check=True,
                            capture_output=True, text=True).stdout.strip()
    return pathlib.Path(prefix) / "src" / "lean"


def notice(text: str, paths: list[str]) -> str:
    # The license requires a notice of change in each modified file.
    names = [f"`{p}`" for p in paths]
    names = names[0] if len(names) == 1 else ", ".join(names[:-1]) + " and\n" + names[-1]
    return text.replace(
        "\nReleased under Apache 2.0 license as described in the file LICENSE.\n",
        "\nReleased under Apache 2.0 license as described in the file LICENSE.\n"
        f"Modified from {names} of the Lean toolchain. See `patches/vcgen/`.\n",
        1)


def translate(mod: str, text: str, src: pathlib.Path) -> str:
    text = notice(text, [f"Lean/Elab/Tactic/VCGen/{mod}.lean"])
    text = apply_rules(RULES, text)
    if mod == "Frontend":
        text = apply_rules(FRONTEND_RULES, text)
        text = STRING.sub(lambda m: VCGEN_NAME.sub("distill", m.group(0)), text)
        path, names = SYNTAX_SOURCE
        syntax = apply_rules(SYNTAX_RULES, select((src / path).read_text(), names, scopes=True))
        syntax = VCGEN_NAME.sub("distill", syntax)
        anchor = "\nnamespace Distillery.Tactic.Distill\n\nopen Lean.Elab.Tactic.VCGen\n"
        assert anchor in text
        text = text.replace(anchor, anchor + "\n" + syntax.rstrip("\n") + "\n", 1)

    def sibling(m: re.Match) -> str:
        line = m.group(0)
        if m.group(2) in MODULES:
            return line + "\n" + m.group(1) + "Distillery.Tactic.Distill." + m.group(2)
        return line

    text = SIBLING_IMPORT.sub(sibling, text)
    # Every translated module sees the hand-written metadata and lemmas.
    first = IMPORT_LINE.search(text).start()
    text = text[:first] + "public import Distillery.Tactic.Distill.Shim\n" + text[first:]
    return module_section(text, mod in META_MODULES)


def unifier(src: pathlib.Path) -> str:
    (main, names), *rest = UNIFIER_SOURCES
    cmds = commands((src / main).read_text())
    imports = [f"public import {p[:-len('.lean')].replace('/', '.')}" for p, _ in UNIFIER_SOURCES]
    imports += [f"public import {m}" for m in UNIFIER_IMPORTS]
    for path, _ in rest:
        imports += [l for l in (src / path).read_text().splitlines() if IMPORT_LINE.match(l + "\n")]
    text = ""
    for name, cmd in cmds:
        if name is not None and name not in names:
            continue
        if cmd.startswith("end "):
            for path, decls in rest:
                text += select((src / path).read_text(), decls)
        cmd = re.sub(r"^(?=(public )?import )", "\n".join(imports) + "\n", cmd, count=1, flags=re.M)
        text += cmd
    missing = set(names) - {n for n, _ in cmds}
    if missing:
        sys.exit(f"sync-vcgen: the toolchain has no declaration {sorted(missing)}")
    text = notice(text, [p for p, _ in UNIFIER_SOURCES])
    text = apply_rules(HEADER_RULES, text)
    # An import of a module that is imported twice stays at its first place, and it is public if
    # one of the imports is public.
    public = {m.group(1) for m in re.finditer(r"^public (?:meta )?import (\S+)$", text, re.M)}
    seen: set[str] = set()
    lines = []
    for line in text.splitlines(keepends=True):
        m = re.match(r"^(?:public )?(meta )?import (\S+)$", line)
        if m:
            if m.group(2) in seen:
                continue
            seen.add(m.group(2))
            if m.group(2) in public:
                line = f"public {m.group(1) or ''}import {m.group(2)}\n"
        lines.append(line)
    return module_section(apply_rules(UNIFIER_RULES, "".join(lines)), False)


def copies(name: str, src: pathlib.Path) -> str:
    imports, sources = COPIES[name]
    paths = [p for p, _ in sources]
    header = (src / paths[0]).read_text().split("-/\n", 1)[0] + "-/\n"
    text = notice(header, paths) + "module\n\n"
    text += "".join(f"public import {i}\n" for i in imports)
    text += "\npublic section\n\nopen Lean Meta Sym Sym.Internal\nopen Std.WP Lean.Order\n"
    text += "\nnamespace Distillery.Tactic.Distill\n\n"
    text += "open Lean.Elab.Tactic.VCGen Lean.Elab.Tactic.VCGen.SpecAttr\n\n"
    for path, decls in sources:
        # A name of the list can be declared in several namespaces of the file, as in `Do/Attr.lean`.
        # The last one is the one of `Lean.Elab.Tactic.VCGen`.
        last = {n: c for n, c in commands((src / path).read_text()) if n in decls}
        missing = set(decls) - set(last)
        if missing:
            sys.exit(f"sync-vcgen: the toolchain has no declaration {sorted(missing)}")
        text += "".join(last[n].rstrip("\n") + "\n\n" for n in decls)
    return apply_rules(COPY_RULES + GOAL_RULES, text) + "end Distillery.Tactic.Distill\n"


def generate(dest: pathlib.Path, patches: bool = True) -> None:
    src = toolchain_src()
    dest.mkdir(parents=True, exist_ok=True)
    for mod in MODULES:
        text = (src / "Lean" / "Elab" / "Tactic" / "VCGen" / f"{mod}.lean").read_text()
        (dest / f"{mod}.lean").write_text(translate(mod, text, src))
    (dest / f"{UNIFIER}.lean").parent.mkdir(parents=True, exist_ok=True)
    (dest / f"{UNIFIER}.lean").write_text(unifier(src))
    for name in COPIES:
        (dest / f"{name}.lean").write_text(copies(name, src))
    series = PATCHES / "series"
    if patches and series.exists():
        for name in series.read_text().split():
            subprocess.run(["patch", "--quiet", "--no-backup-if-mismatch", "-p1", "-d", str(dest.parent.parent.parent),
                            "-i", str(PATCHES / name)], check=True)


def main() -> None:
    args = sys.argv[1:]
    if args not in ([], ["--check"]) and not (len(args) == 2 and args[0] == "--raw"):
        sys.exit(__doc__)
    if "--check" in sys.argv:
        with tempfile.TemporaryDirectory() as tmp:
            tree = pathlib.Path(tmp) / "Distillery" / "Tactic" / "Distill"
            generate(tree)
            differ = [mod for mod in GENERATED
                      if not (OUT / f"{mod}.lean").exists()
                      or (tree / f"{mod}.lean").read_bytes() != (OUT / f"{mod}.lean").read_bytes()]
            for mod in differ:
                print(f"Files {tree / mod}.lean and {OUT / mod}.lean differ")
            sys.exit(1 if differ else 0)
    if "--raw" in sys.argv:
        generate(pathlib.Path(sys.argv[sys.argv.index("--raw") + 1]), patches=False)
        return
    generate(OUT)


if __name__ == "__main__":
    main()
