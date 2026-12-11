"""Compile each lemmas/*.lean against the pinned formal-conjectures / Mathlib and audit axioms.

A file passes when: it has no forbidden token outside comments, Lean reports no error and no sorry,
and every name on its `-- audit:` lines depends only on propext, Classical.choice, Quot.sound.
Run from the formal-conjectures checkout: python3 ../check_lemmas.py ../lemmas
"""
import pathlib
import re
import subprocess
import sys

ALLOWED = {"propext", "Classical.choice", "Quot.sound"}
FORBIDDEN = re.compile(
    r"\b(sorry|admit|axiom|native_decide|unsafe|partial|implemented_by|extern|macro|syntax|elab|"
    r"notation|initialize|run_cmd|simproc|sorryAx|opaque|attribute)\b|#|\"")


def check(path):
    src = path.read_text()
    names = [n for line in src.splitlines() if line.startswith("-- audit:")
             for n in line.split(":", 1)[1].split()]
    if not names:
        return "no `-- audit:` line naming the theorems to audit"
    code = re.sub(r"--.*", "", re.sub(r"/-.*?-/", "", src, flags=re.S))
    bad = FORBIDDEN.search(code)
    if bad:
        line = code[:bad.start()].count("\n") + 1
        return f"forbidden token {bad.group(0)!r} (comment-stripped line {line})"
    tmp = pathlib.Path(f"_check_{path.stem}.lean")
    tmp.write_text(src + "\n" + "".join(f"#print axioms {n}\n" for n in names))
    run = subprocess.run(["lake", "env", "lean", str(tmp)], capture_output=True, text=True)
    out = (run.stdout + run.stderr).replace(str(tmp), path.name)
    lines = out.splitlines()
    for line in lines[:160]:
        print("LEAN| " + line)
    if len(lines) > 160:
        print(f"LEAN| ... {len(lines) - 160} more lines")
    if run.returncode != 0 or re.search(r"\berror\b", out):
        return "Lean reported errors"
    if "sorry" in out:
        return "a declaration uses sorry"
    for n in names:
        m = re.search(r"'" + re.escape(n) + r"' depends on axioms: \[([^\]]*)\]", out)
        if m:
            extra = {a.strip() for a in m.group(1).split(",")} - ALLOWED
            if extra:
                return f"{n} depends on extra axioms {sorted(extra)}"
        elif f"'{n}' does not depend on any axioms" not in out:
            return f"no axiom report for {n}"
    return None


if __name__ == "__main__":
    failed = False
    files = sorted(pathlib.Path(sys.argv[1]).glob("*.lean"))
    for f in files:
        why = check(f)
        print(f"VERDICT {f.name}: " + ("accepted (no sorry; axioms propext, Classical.choice, Quot.sound only)"
                                       if why is None else "REJECTED: " + why))
        failed |= why is not None
    sys.exit(1 if failed or not files else 0)
