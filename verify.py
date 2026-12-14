#!/usr/bin/env python3
"""
Verification script for the Lean 4 formalization of arXiv:2611.23461
(Planar Skorokhod Embedding Perimeter Optimization).

Checks:
  1. Zero occurrences of `sorry`, `admit`, custom `axiom`, or `native_decide`
     in lean/SkorokhodPerimeter/*.lean.
  2. Full `lake build` succeeds with exit code 0.
  3. `#print axioms OMA.S_arxiv_2611_23461.main` depends ONLY on
     `[propext, Classical.choice, Quot.sound]`.
"""

import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent
LEAN_DIR = ROOT / "lean"
SRC_DIR = LEAN_DIR / "SkorokhodPerimeter"

FORBIDDEN_PATTERNS = [
    ("sorry", re.compile(r"\bsorry\b")),
    ("admit", re.compile(r"\badmit\b")),
    ("custom axiom", re.compile(r"^\s*axiom\b", re.MULTILINE)),
    ("native_decide", re.compile(r"\bnative_decide\b")),
]

EXPECTED_AXIOMS = (
    "'OMA.S_arxiv_2611_23461.main' depends on axioms: "
    "[propext, Classical.choice, Quot.sound]"
)


def strip_comments(text: str) -> str:
    text = re.sub(r"/-.*?-/", "", text, flags=re.DOTALL)
    text = re.sub(r"--[^\n]*", "", text)
    return text


def check_forbidden() -> bool:
    print("[1/3] Scanning Lean source files for forbidden tokens...")
    ok = True
    lean_files = sorted(SRC_DIR.glob("*.lean"))
    if not lean_files:
        print("ERROR: No .lean files found in", SRC_DIR)
        return False
    for path in lean_files:
        cleaned = strip_comments(path.read_text(encoding="utf-8"))
        for label, pat in FORBIDDEN_PATTERNS:
            if pat.search(cleaned):
                print(f"ERROR: Found {label} in {path.relative_to(ROOT)}")
                ok = False
    if ok:
        print(f"OK: Scanned {len(lean_files)} files; zero sorry/admit/axiom/native_decide.")
    return ok


def run_lake_build() -> bool:
    print("[2/3] Running `lake build`...")
    proc = subprocess.run(["lake", "build"], cwd=LEAN_DIR)
    if proc.returncode != 0:
        print(f"ERROR: `lake build` failed with exit code {proc.returncode}")
        return False
    print("OK: `lake build` succeeded.")
    return True


def check_axioms() -> bool:
    print("[3/3] Checking theorem type and axioms via `lake env lean --stdin`...")
    snippet = (
        "import SkorokhodPerimeter.Main\n"
        "#check @OMA.S_arxiv_2611_23461.main\n"
        "#print axioms OMA.S_arxiv_2611_23461.main\n"
    )
    proc = subprocess.run(
        ["lake", "env", "lean", "--stdin"],
        input=snippet,
        text=True,
        capture_output=True,
        cwd=LEAN_DIR,
    )
    print(proc.stdout.strip())
    if proc.returncode != 0:
        print(proc.stderr)
        print(f"ERROR: Lean axiom check exited with code {proc.returncode}")
        return False
    if EXPECTED_AXIOMS not in proc.stdout:
        print(f"ERROR: Expected line not found:\n  {EXPECTED_AXIOMS}")
        return False
    print("OK: Exact standard axioms verified.")
    return True


def main() -> int:
    if not check_forbidden():
        return 1
    if not run_lake_build():
        return 1
    if not check_axioms():
        return 1
    print("\nALL VERIFICATION CHECKS PASSED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
