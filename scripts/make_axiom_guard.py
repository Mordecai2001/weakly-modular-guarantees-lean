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
gap_recursion_credit one_round_credit suffix_credit gap_credit_scalar phi_anti_c phi_mono_x
Phi_anti_c chain_sum_le curvature_step_credit_run curvature_step_credit_disjoint_run
inv_accum_start superadd_step_credit_run round_basic_run gap_upper_run round_ineqs_credit_run
gap_bound_credit_run credit_a_facts theorem1_credit_run theorem1_credit_run_Phi theorem1_credit
theorem1_credit_Phi supermod_floor_run theorem1_credit_max_run theorem1_credit_max
theorem1_credit_floor_run theorem2_credit_run theorem2_credit_run_Phi theorem2_credit
theorem2_credit_Phi credit_a_le_alpha theorem1_credit_ge_old theorem1_credit_Phi_ge_old
beta_le_old_c theorem2_credit_ge_old theorem2_credit_Phi_ge_old theorem1_credit_max_ge_old
jointY_ge_max jointY_ge_max_Phi joint_step joint_scalar joint_bound_run joint_bound
joint_bound_ge_credit joint_attained
superadd_first first_rigidity first_facts first_bound_run first_bound first_dominates first_strict
first_beta_zero first_example first_cut baseline_cut Clipped.attained_of_steps Clipped.clipped_attained
inverse_floor pair_backward interior_infeasible sharp_cuts completion_optimal
RunExact.best_constants RunExact.attained
Orbit.counts_iff Orbit.equal_counts_perm Completion.last_block Completion.extend
Prefix.excess
Prefix.mean_le
Prefix.repair
Prefix.exact_projection
Prefix.add_blocks
Prefix.suffix
Triples.move
Triples.lottery
Triples.mix_valid
Triples.combine
Triples.telescope
Triples.attain
Triples.mixed
Triples.triangle
Triples.corners
Triples.long_capacity
Triples.short_capacity
Triples.endpoint
Triples.one_scale
Interaction.cancellation
Interaction.diff_sum
Interaction.obstruction
Interaction.sound
Interaction.lower
Interaction.free4_lower
Interaction.free5_lower
Interaction.restricted4_lower
Interaction.restricted5_lower
Seeds.boxPaths1
Seeds.boxSlice1_0
Seeds.boxSlice1_1
Seeds.boxSlice1_2
Seeds.boxPaths2
Seeds.boxSlice2_0
Seeds.boxSlice2_1
Seeds.boxSlice2_2
Seeds.boxSlice2_3
Seeds.boxSlice2_4
Seeds.boxSlice2_5
Seeds.boxSlice2_6
Seeds.boxSlice2_7
Seeds.boxSlice2_8
Seeds.boxPaths3
Seeds.boxSlice3_0
Seeds.boxSlice3_1
Seeds.boxSlice3_2
Seeds.boxSlice3_3
Seeds.boxSlice3_4
Seeds.boxSlice3_5
Seeds.boxSlice3_6
Seeds.boxSlice3_7
Seeds.boxSlice3_8
Seeds.boxSlice3_9
Seeds.boxSlice3_10
Seeds.boxSlice3_11
Seeds.boxSlice3_12
Seeds.boxSlice3_13
Seeds.boxSlice3_14
Seeds.boxSlice3_15
Seeds.boxSlice3_16
Seeds.boxSlice3_17
Seeds.boxSlice3_18
Seeds.boxSlice3_19
Seeds.boxSlice3_20
Seeds.boxSlice3_21
Seeds.boxSlice3_22
Seeds.boxSlice3_23
Seeds.boxSlice3_24
Seeds.boxSlice3_25
Seeds.boxSlice3_26
Seeds.lowerPaths1
Seeds.lowerSlice1_0
Seeds.lowerSlice1_1
Seeds.lowerSlice1_2
Seeds.lowerPaths2
Seeds.lowerSlice2_0
Seeds.lowerSlice2_1
Seeds.lowerSlice2_2
Seeds.lowerSlice2_3
Seeds.lowerSlice2_4
Seeds.lowerSlice2_5
Seeds.lowerSlice2_6
Seeds.lowerSlice2_7
Seeds.lowerSlice2_8
Seeds.lowerPaths3
Seeds.lowerSlice3_0
Seeds.lowerSlice3_1
Seeds.lowerSlice3_2
Seeds.lowerSlice3_3
Seeds.lowerSlice3_4
Seeds.lowerSlice3_5
Seeds.lowerSlice3_6
Seeds.lowerSlice3_7
Seeds.lowerSlice3_8
Seeds.lowerSlice3_9
Seeds.lowerSlice3_10
Seeds.lowerSlice3_11
Seeds.lowerSlice3_12
Seeds.lowerSlice3_13
Seeds.lowerSlice3_14
Seeds.lowerSlice3_15
Seeds.lowerSlice3_16
Seeds.lowerSlice3_17
Seeds.lowerSlice3_18
Seeds.lowerSlice3_19
Seeds.lowerSlice3_20
Seeds.lowerSlice3_21
Seeds.lowerSlice3_22
Seeds.lowerSlice3_23
Seeds.lowerSlice3_24
Seeds.lowerSlice3_25
Seeds.lowerSlice3_26
Seeds.middlePaths1
Seeds.middleSlice1_0
Seeds.middleSlice1_1
Seeds.middleSlice1_2
Seeds.middlePaths2
Seeds.middleSlice2_0
Seeds.middleSlice2_1
Seeds.middleSlice2_2
Seeds.middleSlice2_3
Seeds.middleSlice2_4
Seeds.middleSlice2_5
Seeds.middleSlice2_6
Seeds.middleSlice2_7
Seeds.middleSlice2_8
Seeds.middlePaths3
Seeds.middleSlice3_0
Seeds.middleSlice3_1
Seeds.middleSlice3_2
Seeds.middleSlice3_3
Seeds.middleSlice3_4
Seeds.middleSlice3_5
Seeds.middleSlice3_6
Seeds.middleSlice3_7
Seeds.middleSlice3_8
Seeds.middleSlice3_9
Seeds.middleSlice3_10
Seeds.middleSlice3_11
Seeds.middleSlice3_12
Seeds.middleSlice3_13
Seeds.middleSlice3_14
Seeds.middleSlice3_15
Seeds.middleSlice3_16
Seeds.middleSlice3_17
Seeds.middleSlice3_18
Seeds.middleSlice3_19
Seeds.middleSlice3_20
Seeds.middleSlice3_21
Seeds.middleSlice3_22
Seeds.middleSlice3_23
Seeds.middleSlice3_24
Seeds.middleSlice3_25
Seeds.middleSlice3_26
Interaction.free4_ratio
Interaction.free5_ratio
Interaction.restricted4_ratio
Interaction.restricted5_ratio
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
    "import WeaklyModularCurvature.Joint",
    "import WeaklyModularCurvature.JointTight",
    "import WeaklyModularCurvature.Clipped",
    "import WeaklyModularCurvature.RunExact",
    "import WeaklyModularCurvature.Sharp",
    "import WeaklyModularCurvature.Orbit",
    "import WeaklyModularCurvature.Prefix",
    "import WeaklyModularCurvature.Suffix",
    "import WeaklyModularCurvature.Lottery",
    "import WeaklyModularCurvature.Lift",
    "import WeaklyModularCurvature.Local",
    "import WeaklyModularCurvature.Interaction",
    "import WeaklyModularCurvature.Order4",
    "import WeaklyModularCurvature.Order5",
    "import WeaklyModularCurvature.Seeds",
    "import WeaklyModularCurvature.SeedBox1",
    "import WeaklyModularCurvature.SeedBox2",
    "import WeaklyModularCurvature.SeedBox3",
    "import WeaklyModularCurvature.SeedLower1",
    "import WeaklyModularCurvature.SeedLower2",
    "import WeaklyModularCurvature.SeedLower3",
    "import WeaklyModularCurvature.SeedMiddle1",
    "import WeaklyModularCurvature.SeedMiddle2",
    "import WeaklyModularCurvature.SeedMiddle3",
    "import WeaklyModularCurvature.Separation",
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
