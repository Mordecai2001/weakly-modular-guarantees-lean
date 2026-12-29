"""Audit the compiled Lean dependencies of the statements in the paper.

Run after lake build. The text scan covers the project's top-level declaration
style. Internal equation lemmas and structure projections are traversed as
dependencies, but do not count as hand-written source declarations.
"""
from pathlib import Path
import argparse, re, subprocess

ROOT = Path(__file__).resolve().parents[1]
NS = "WeaklyModularCurvature."
ROOTS = {NS + n for n in """
Blocks.comparisons
Blocks.limits
Blocks.sharp
Clipped.clipped_attained
Interaction.minimum4
Interaction.minimum5
Interaction.optimum4
Interaction.optimum5
Oracle.deterministic
Oracle.randomized
Prefix.fixed_pattern
Prefix.minimum_iff
Prefix.price_at_minimum
RunExact.attained
Schedule.G_equal_sizes
Schedule.G_front
Schedule.best_schedule
Schedule.schedule_attained
Schedule.schedule_bound
Triples.geometric_lower
Triples.sharp_endpoint
Triples.uniform_minimum
first_bound
first_bound_run
first_dominates
jointY_ge_max_Phi
joint_bound_ge_credit
supermod_floor_run
theorem1_credit
theorem1_credit_Phi
theorem1_credit_run
theorem1_credit_run_Phi
theorem2_credit
theorem2_credit_Phi
theorem2_credit_run
theorem2_credit_run_Phi
""".split()}

DUMP = r"""import WeaklyModularCurvature
open Lean in
#eval show CoreM Unit from do
  let env ← getEnv
  let ours := fun (n : Name) => (`WeaklyModularCurvature).isPrefixOf n
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if ours mod then
      for n in data.constNames, ci in data.constants do
        let ds := ci.getUsedConstantsAsSet.toList.filter fun d =>
          match env.getModuleIdxFor? d with
          | some i => ours env.header.moduleNames[i]!
          | none => false
        IO.println ("NODE\t" ++ mod.toString ++ "\t" ++ n.toString ++ "\t" ++
          String.intercalate "\t" (ds.map Name.toString))
"""


DECL = re.compile(
    r"^(?:@\[[^\n]*?\]\s*)?"
    r"(?:(?:private|noncomputable|protected|unsafe|partial|scoped)\s+)*"
    r"(theorem|lemma|def|abbrev|inductive|structure|instance|class|opaque)"
    r"\s+([^\s:({\[=]+)"
)


def names(source):
    """Read names from the unindented declarations used in the library."""
    stack = []
    for line in source.splitlines():
        if line.startswith("namespace "):
            stack.append(line.split()[1])
        if line.startswith("end ") and stack and stack[-1] == line.split()[1]:
            stack.pop()
        match = DECL.match(line)
        if match:
            yield ".".join(stack + [match[2]]), match[1]


def audit(data):
    graph = {}
    for line in data.splitlines():
        if not line.startswith("NODE\t"):
            continue
        _, module, name, *edges = line.split("\t")
        graph.setdefault(name, set()).update(e for e in edges if e)
    seen, todo = set(), list(ROOTS)
    while todo:
        n = todo.pop()
        if n not in seen:
            if n not in graph:
                raise SystemExit(f"Missing declaration from compiled graph: {n}")
            seen.add(n)
            todo.extend(graph[n] - seen)
    proofs, written = set(), set()
    lib = ROOT / NS[:-1]
    for file in lib.glob("*.lean"):
        if file.stem == 'Axioms':
            continue
        for name, kind in names(file.read_text(encoding="utf8")):
            written.add(name)
            if kind in {"theorem", "lemma"}:
                proofs.add(name)
    guards = set(re.findall(r"^#print axioms (.+)$",
        (lib / "Axioms.lean").read_text(encoding="utf8"), re.M))
    # Generated public names (e.g. structure projections) sit below an
    # explicit declaration. Catch unexpected declarations the scanner missed.
    unknown = {n for n in graph if n.startswith(NS) and n not in written
               and not any(n.startswith(p + ".") for p in written)}
    for reason, diff in (("Unrecognized public declaration", unknown),
                         ("Unreferenced source", written - seen),
                         ("Missing proof root", ROOTS - proofs),
                         ("Missing guard", proofs - guards),
                         ("Unexpected guard", guards - proofs)):
        if diff:
            raise SystemExit(f"{reason}: {sorted(diff)}")
    print(f"{len(ROOTS)} roots, {len(proofs)} guarded proofs, "
          f"{len(written)} explicit declarations, all reachable")
    return seen


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--graph", type=Path, help="read a previously captured compiled graph")
    args = parser.parse_args()
    data = args.graph.read_text(encoding="utf8") if args.graph else subprocess.run(
        ["lake", "env", "lean", "--stdin"], input=DUMP, cwd=ROOT, encoding="utf8",
        stdout=subprocess.PIPE, check=True).stdout
    audit(data)
