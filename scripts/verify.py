"""Check the formalization and write the facts the paper prints about it.

Run from the lean/ folder:

    python scripts/verify.py            # build (includes the axiom guard), digest, report
    python scripts/verify.py --project-kernel   # replay each project module from its imports
    python scripts/verify.py --kernel   # also replay everything in leanchecker (slow:
                                        # it rechecks all of Mathlib, 30 min or more)

It writes verification/report.txt and verification/lean_verification.tex. The paper
inputs the .tex file, so the PDF always shows the digest of the sources it describes.
"""
from concurrent.futures import ThreadPoolExecutor
import datetime
import hashlib
import json
import pathlib
import re
import subprocess
import sys

ROOT = pathlib.Path(__file__).resolve().parent.parent
OUT = ROOT / "verification"


def run(cmd):
    print("$", " ".join(cmd), flush=True)
    res = subprocess.run(cmd, cwd=ROOT, capture_output=True, text=True, encoding="utf-8")
    if res.returncode != 0:
        sys.exit(f"FAILED: {' '.join(cmd)}\n{res.stdout}\n{res.stderr}")
    return res.stdout + res.stderr


def source_files():
    files = [ROOT / "lean-toolchain", ROOT / "lakefile.toml", ROOT / "lake-manifest.json",
             ROOT / "WeaklyModularCurvature.lean"]
    files += sorted((ROOT / "WeaklyModularCurvature").glob("*.lean"))
    return files


def digest(files):
    h = hashlib.sha256()
    for f in files:
        h.update(f.relative_to(ROOT).as_posix().encode())
        h.update(b"\0")
        h.update(f.read_bytes().replace(b"\r\n", b"\n"))
        h.update(b"\0")
    return h.hexdigest()


def main():
    kernel = "--kernel" in sys.argv
    project = "--project-kernel" in sys.argv
    text = "".join(f.read_text(encoding="utf-8") for f in source_files())
    for bad in ("sorry", "admit", "native_decide"):
        if re.search(rf"\b{bad}\b", text):
            sys.exit(f"source contains `{bad}`")
    if re.search(r"^\s*axiom\s", text, re.M):
        sys.exit("source declares an axiom")

    run(["lake", "build"])  # WeaklyModularCurvature/Axioms.lean guards every axiom report
    jobs = []
    if kernel:
        jobs.append(["lake", "env", "leanchecker", "--fresh", "WeaklyModularCurvature"])
    if project:
        # Ten modules at a time: one call for the whole project loads Mathlib once per module
        # and needs more than 500 GB of memory. The root module only has imports.
        mods = [f"WeaklyModularCurvature.{f.stem}"
                for f in sorted((ROOT / "WeaklyModularCurvature").glob("*.lean"))]
        jobs += [["lake", "env", "leanchecker", *mods[i:i + 10]] for i in range(0, len(mods), 10)]
    with ThreadPoolExecutor(max_workers=3) as pool:
        for output in pool.map(run, jobs):
            print(output, flush=True)

    files = source_files()
    sha = digest(files)
    toolchain = (ROOT / "lean-toolchain").read_text().strip().split(":")[-1]
    manifest = json.loads((ROOT / "lake-manifest.json").read_text())
    mathlib = next(p for p in manifest["packages"] if p["name"] == "mathlib")
    guards = (ROOT / "WeaklyModularCurvature" / "Axioms.lean").read_text(encoding="utf-8")
    n_guards = guards.count("#guard_msgs in")
    lean_files = [f for f in files if f.suffix == ".lean" and f.name != "Axioms.lean"]
    n_lines = sum(len(f.read_text(encoding="utf-8").splitlines()) for f in lean_files)
    today = datetime.date.today().isoformat()

    OUT.mkdir(exist_ok=True)
    (OUT / "report.txt").write_text(
        f"date: {today}\nlean: {toolchain}\nmathlib: {mathlib['rev']}\n"
        f"source sha256: {sha}\nresults with guarded axiom reports: {n_guards}\n"
        f"lines (without the guard file): {n_lines}\n"
        f"project kernel replay (leanchecker): {'passed' if project else 'not run'}\n"
        f"kernel replay (leanchecker --fresh): {'passed' if kernel else 'not run'}\n",
        encoding="utf-8")
    tex = [
        "% Written by lean/scripts/verify.py. Do not edit by hand.",
        rf"\newcommand{{\leanverifydate}}{{{today}}}",
        rf"\newcommand{{\leantoolchain}}{{{toolchain}}}",
        rf"\newcommand{{\leanmathlibrev}}{{{mathlib['rev'][:12]}}}",
        rf"\newcommand{{\leandigest}}{{{sha}}}",
        rf"\newcommand{{\leanshortdigest}}{{{sha[:12]}}}",
        rf"\newcommand{{\leanguards}}{{{n_guards}}}",
        rf"\newcommand{{\leanlines}}{{{n_lines}}}",
        rf"\newcommand{{\leankernelreplay}}{{{'yes' if kernel else 'no'}}}",
    ]
    (OUT / "lean_verification.tex").write_text("\n".join(tex) + "\n", encoding="utf-8")
    print((OUT / "report.txt").read_text(encoding="utf-8"))


if __name__ == "__main__":
    main()
