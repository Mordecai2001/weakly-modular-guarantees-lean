"""Generate WeaklyModularCurvature/Axioms.lean: one `#guard_msgs` check per marked result.

Run from the lean/ folder. It prints the axioms of every name, refuses anything beyond
Lean's three standard axioms, and writes the guard file with the exact messages.
"""
import os
import re
import subprocess
import sys

NAMES = """
gain_nonneg chain_rule telescoping submod_set_iff_DR submodRatio_of_DR supermodRatio_of_DR
submodRatio_of_all eta_one_of_q1 supermod_global_restrict generalized_curvature_iff
inverse_curvature_iff gamma_of_beta set_inv_curv_gen set_inv_curv
Examples.complementary_pair Examples.redundant_pair Examples.redundant_superadd
Examples.redundant_total_curvature trapF_gain trapF_alpha_zero trapF_mono trap_greedy
trap_batch trap_parameters F1 F2 F3
gap_recursion_gap curvature_step averaging_step batch_step superadd_step total_curvature_dr
known_nwf known_cc known_dk known_bian known_bogunovic known_sakaue known_sakaue_submodular
recover_bian recover_jmm submodRatio_one_of_submodular
theorem1 theorem1_exp theorem1_Phi theorem1_no_overlap theorem2 theorem2_Phi
theorem2_no_overlap four_parameter four_parameter_exp Phi_le_phi gap_recursion no_overlap
F_runA Out_eq_of_disjoint Kn_ge greedy_sum curv_accum inv_accum superadd_bound round_ineqs
round_ineq_aprime one_round one_round_g phi_succ phi_bounds phi_key step_abstract suffix_step
theorem1_scalar weaklyModular_of_DR weaklyModular_of_curvature theorem1_wm
runSubmodRatio_of runSupermodRatio_of runCurvature_of runInvCurvature_of runSuperadd_of
set_curv_gen set_inv_curv_run curv_accum_run inv_accum_run superadd_bound_run round_ineqs_run
round_ineq_aprime_run batch_step_run no_overlap_run theorem1_run theorem1_run_Phi
theorem1_no_overlap_run theorem2_run theorem2_run_Phi theorem2_no_overlap_run
four_parameter_run four_parameter_run_exp
theorem1_one_eta theorem1_one_eta_exp theorem2_one_eta_run theorem2_one_eta_run_Phi theorem2_one_eta
theorem2_one_eta_Phi four_parameter_one_eta_run four_parameter_one_eta_run_exp four_parameter_one_eta
four_parameter_one_eta_exp
""".split()

STANDARD = {"propext", "Classical.choice", "Quot.sound"}

probe = "import WeaklyModularCurvature\n" + "".join(
    f"#print axioms WeaklyModularCurvature.{n}\n" for n in NAMES)
with open("AxiomProbe.lean", "w", encoding="utf-8", newline="\n") as f:
    f.write(probe)
res = subprocess.run(["lake", "env", "lean", "AxiomProbe.lean"], capture_output=True,
                     text=True, encoding="utf-8")
os.remove("AxiomProbe.lean")
out = res.stdout + res.stderr
if res.returncode != 0:
    sys.exit("lean failed:\n" + out)

msgs = {}
for line in out.splitlines():
    m = re.match(r"'WeaklyModularCurvature\.(.+?)' (depends on axioms: \[(.*)\]|does not depend on any axioms)", line)
    if m:
        name = m.group(1)
        axioms = set(a.strip() for a in m.group(3).split(",")) if m.group(3) else set()
        bad = axioms - STANDARD
        if bad:
            sys.exit(f"{name} uses nonstandard axioms {bad}")
        msgs[name] = line.strip()
missing = [n for n in NAMES if n not in msgs]
if missing:
    sys.exit(f"no axiom report for {missing}\n{out}")

lines = [
    "import WeaklyModularCurvature.Facts",
    "import WeaklyModularCurvature.Classes",
    "import WeaklyModularCurvature.Examples",
    "import WeaklyModularCurvature.Known",
    "import WeaklyModularCurvature.OneEta",
    "",
    "/-!",
    "# Axiom guard",
    "",
    "Every result marked in the paper has its axiom report checked here with `#guard_msgs`.",
    "`lake build` fails if any of them comes to depend on `sorryAx` or on an axiom beyond",
    "`propext`, `Classical.choice` and `Quot.sound`. Regenerate with",
    "`python scripts/make_axiom_guard.py` after adding results.",
    "-/",
    "",
]
for n in NAMES:
    lines += [f"/-- info: {msgs[n]} -/", "#guard_msgs in", f"#print axioms WeaklyModularCurvature.{n}", ""]
with open(os.path.join("WeaklyModularCurvature", "Axioms.lean"), "w", encoding="utf-8", newline="\n") as f:
    f.write("\n".join(lines))
print(f"wrote {len(NAMES)} guards")
for n in NAMES:
    if "depends on axioms: [propext, Classical.choice, Quot.sound]" not in msgs[n]:
        print("  note:", msgs[n])
