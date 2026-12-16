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
Triples.prefix_witness
Triples.weaker
Triples.from_tiles
Prefix.reserve
Prefix.bounds_iff
Prefix.price_at_minimum
Triples.crude
Triples.two_capacity
Triples.one_capacity
Triples.tileBox1_row0
Triples.tileBox1_row1
Triples.tileBox1_row2
Triples.tileBox1_checked
Triples.tileBox2_row0
Triples.tileBox2_row1
Triples.tileBox2_row2
Triples.tileBox2_row3
Triples.tileBox2_row4
Triples.tileBox2_row5
Triples.tileBox2_row6
Triples.tileBox2_row7
Triples.tileBox2_row8
Triples.tileBox2_checked
Triples.tileBox3_row0
Triples.tileBox3_row1
Triples.tileBox3_row2
Triples.tileBox3_row3
Triples.tileBox3_row4
Triples.tileBox3_row5
Triples.tileBox3_row6
Triples.tileBox3_row7
Triples.tileBox3_row8
Triples.tileBox3_row9
Triples.tileBox3_row10
Triples.tileBox3_row11
Triples.tileBox3_row12
Triples.tileBox3_row13
Triples.tileBox3_row14
Triples.tileBox3_row15
Triples.tileBox3_row16
Triples.tileBox3_row17
Triples.tileBox3_row18
Triples.tileBox3_row19
Triples.tileBox3_row20
Triples.tileBox3_row21
Triples.tileBox3_row22
Triples.tileBox3_row23
Triples.tileBox3_row24
Triples.tileBox3_row25
Triples.tileBox3_row26
Triples.tileBox3_checked
Triples.tileLower1_row0
Triples.tileLower1_row1
Triples.tileLower1_row2
Triples.tileLower1_checked
Triples.tileLower2_row0
Triples.tileLower2_row1
Triples.tileLower2_row2
Triples.tileLower2_row3
Triples.tileLower2_row4
Triples.tileLower2_row5
Triples.tileLower2_row6
Triples.tileLower2_row7
Triples.tileLower2_row8
Triples.tileLower2_checked
Triples.tileLower3_row0
Triples.tileLower3_row1
Triples.tileLower3_row2
Triples.tileLower3_row3
Triples.tileLower3_row4
Triples.tileLower3_row5
Triples.tileLower3_row6
Triples.tileLower3_row7
Triples.tileLower3_row8
Triples.tileLower3_row9
Triples.tileLower3_row10
Triples.tileLower3_row11
Triples.tileLower3_row12
Triples.tileLower3_row13
Triples.tileLower3_row14
Triples.tileLower3_row15
Triples.tileLower3_row16
Triples.tileLower3_row17
Triples.tileLower3_row18
Triples.tileLower3_row19
Triples.tileLower3_row20
Triples.tileLower3_row21
Triples.tileLower3_row22
Triples.tileLower3_row23
Triples.tileLower3_row24
Triples.tileLower3_row25
Triples.tileLower3_row26
Triples.tileLower3_checked
Triples.tileMiddle1_row0
Triples.tileMiddle1_row1
Triples.tileMiddle1_row2
Triples.tileMiddle1_checked
Triples.tileMiddle2_row0
Triples.tileMiddle2_row1
Triples.tileMiddle2_row2
Triples.tileMiddle2_row3
Triples.tileMiddle2_row4
Triples.tileMiddle2_row5
Triples.tileMiddle2_row6
Triples.tileMiddle2_row7
Triples.tileMiddle2_row8
Triples.tileMiddle2_checked
Triples.tileMiddle3_row0
Triples.tileMiddle3_row1
Triples.tileMiddle3_row2
Triples.tileMiddle3_row3
Triples.tileMiddle3_row4
Triples.tileMiddle3_row5
Triples.tileMiddle3_row6
Triples.tileMiddle3_row7
Triples.tileMiddle3_row8
Triples.tileMiddle3_row9
Triples.tileMiddle3_row10
Triples.tileMiddle3_row11
Triples.tileMiddle3_row12
Triples.tileMiddle3_row13
Triples.tileMiddle3_row14
Triples.tileMiddle3_row15
Triples.tileMiddle3_row16
Triples.tileMiddle3_row17
Triples.tileMiddle3_row18
Triples.tileMiddle3_row19
Triples.tileMiddle3_row20
Triples.tileMiddle3_row21
Triples.tileMiddle3_row22
Triples.tileMiddle3_row23
Triples.tileMiddle3_row24
Triples.tileMiddle3_row25
Triples.tileMiddle3_row26
Triples.tileMiddle3_checked
Triples.tileOne1_row0
Triples.tileOne1_row1
Triples.tileOne1_checked
Triples.tileOne2_row0
Triples.tileOne2_row1
Triples.tileOne2_row2
Triples.tileOne2_row3
Triples.tileOne2_checked
Triples.tileOne3_row0
Triples.tileOne3_row1
Triples.tileOne3_row2
Triples.tileOne3_row3
Triples.tileOne3_row4
Triples.tileOne3_row5
Triples.tileOne3_row6
Triples.tileOne3_row7
Triples.tileOne3_checked
Triples.tileOne3B_row0
Triples.tileOne3B_row1
Triples.tileOne3B_row2
Triples.tileOne3B_row3
Triples.tileOne3B_row4
Triples.tileOne3B_row5
Triples.tileOne3B_row6
Triples.tileOne3B_row7
Triples.tileOne3B_checked
Triples.select_two
Triples.select_one
Triples.ns
Triples.fund_two
Triples.fund_one
Triples.Base.hd
Triples.Base.hO
Triples.Base.Hb
Triples.Base.row_gain
Triples.Base.row_ratio
Triples.Base.valid
Interaction.Fibers.unit_gain
Interaction.Fibers.mass
Interaction.Fibers.pair_sound
Interaction.referenced
Interaction.primal
Prefix.remaining
Prefix.batch
Prefix.charged
Prefix.project
Prefix.cut
Interaction.eval_compact
Interaction.alt_formula
Interaction.diff_congr
Interaction.add_differences
Triples.force
Triples.sharp_endpoint
Interaction.optimum4
Interaction.minimum4
Interaction.optimum5
Interaction.minimum5
Interaction.apart
Interaction.mk_fibers
Interaction.empty_point
Interaction.goal_point
Interaction.prefix_point
Interaction.layout4
Interaction.layout5
Interaction.chain
Interaction.Fibers.cap
Interaction.Fibers.onAxis
Interaction.Fibers.free
Interaction.Fibers.inc
Interaction.Fibers.next
Triples.geo_clip
Triples.geo_pos
Interaction.eval_steps
Interaction.local_rows
Interaction.count_mono
Interaction.count_curvature
Interaction.count_ratios
Interaction.grid4
Interaction.grid5
Triples.Box.Point.vm
Triples.Box.Point.twoline
Triples.Box.Point.linear
Triples.Box.Point.quadle
Triples.Box.Point.c_le
Triples.Box.Point.h_le
Triples.Box.Point.compare
Triples.Box.Point.ratio
Triples.Box.Point.msum
Interaction.pop_insert
Interaction.available
Interaction.decoding
Interaction.is_nested
Interaction.coded_gain
Interaction.coded_sum
Interaction.labeled
Triples.Box.Point.valid_row
Triples.Box.Point.read4
Triples.Box.Point.each
Triples.Box.Point.realize
Interaction.separation4
Interaction.no_overlap4
Interaction.separation5
Interaction.no_overlap5
Interaction.extract
Interaction.exhaustive
Interaction.induction_bound
Interaction.overlap_bound
Interaction.overlap4
Interaction.overlap5
Triples.Panel.marginal
Triples.Panel.low
Triples.Panel.bot
Triples.Panel.valid
Prefix.inside_cost
Prefix.fixed_pattern
Prefix.minimum_iff
Prefix.grows
Prefix.past_mem
Prefix.slope
Prefix.complete
Triples.position
Triples.sample_of_tile
Triples.power_floor
Triples.region_cases
Triples.consumption
Triples.four_load
Triples.single_limit
Prefix.restrict
Prefix.relabel
Prefix.weighted
Prefix.average
Triples.lower_k
Triples.rescale
Triples.uniform
Triples.sample_copy
Triples.lab_inj
Triples.O_card
Triples.Q_card
Triples.Q_mem
Triples.trace
Triples.noO
Triples.future
Triples.prior_dis
Triples.pos_mono
Triples.pos_succ
Triples.pos_small
Triples.pos_lt
Triples.room_key
Triples.run_number
Interaction.free4_rows
Interaction.free4_bound
Interaction.restricted4_rows
Interaction.restricted4_bound
Interaction.group4_0
Interaction.group4_1
Interaction.group4_2
Interaction.group4_3
Interaction.group4_4
Interaction.group4_5
Interaction.group4_6
Interaction.group4_7
Interaction.group4_8
Interaction.group4_9
Interaction.group4_10
Interaction.group4_11
Interaction.valid4
Interaction.attained4
Interaction.free5_rows
Interaction.free5_bound
Interaction.restricted5_rows
Interaction.restricted5_bound
Interaction.group5_0
Interaction.group5_1
Interaction.group5_2
Interaction.group5_3
Interaction.group5_4
Interaction.group5_5
Interaction.group5_6
Interaction.group5_7
Interaction.group5_8
Interaction.group5_9
Interaction.group5_10
Interaction.group5_11
Interaction.group5_12
Interaction.group5_13
Interaction.group5_14
Interaction.group5_15
Interaction.group5_16
Interaction.group5_17
Interaction.group5_18
Interaction.group5_19
Interaction.group5_20
Interaction.group5_21
Interaction.group5_22
Interaction.group5_23
Interaction.group5_24
Interaction.group5_25
Interaction.group5_26
Interaction.group5_27
Interaction.valid5
Interaction.attained5
Triples.digits
Triples.decode
Triples.nested
Triples.space
Triples.gain_number
Triples.sum_number
Interaction.spend_of_run
Triples.transfer
Triples.uniform_witness
Triples.uniform_minimum
Triples.usetileBox1
Triples.usetileBox2
Triples.usetileBox3
Triples.usetileLower1
Triples.usetileLower2
Triples.usetileLower3
Triples.usetileMiddle1
Triples.usetileMiddle2
Triples.usetileMiddle3
Triples.usetileOne1
Triples.usetileOne2
Triples.usetileOne3
Triples.usetileOne3B
Triples.capG
Triples.effective
Triples.geom_phi
Triples.geometric_lower
Triples.attain_samples
Interaction.goal_card
Interaction.coloring
Interaction.position
Interaction.prior
Interaction.at_round
Interaction.goal_index
Interaction.prefix_path
Interaction.realize
Interaction.witness4_run
Interaction.witness5_run
Blocks.marginal
Blocks.dr
Blocks.total
Blocks.normalized
Blocks.eta
Blocks.sharp
Blocks.joint_sandwich
Blocks.limits
Blocks.comparisons
Oracle.base_ok
Oracle.bump_ok
Oracle.base_gain
Oracle.spike_gain
Oracle.base_score
Oracle.hidden_bounds
Oracle.separated
Oracle.hit
Oracle.deterministic
Oracle.randomized
Oracle.passes_base
Oracle.fails_bump
Oracle.same_run
Oracle.run_cost
Ratio.weight_union
Ratio.subproblem
Ratio.weight_pos
Ratio.nested
Ratio.solve
Ratio.compute
Ratio.cut
Ratio.curvature
Ratio.recorded
Ratio.common
Spectral.reverse
Spectral.trace_positive
Spectral.ratio
Spectral.restrict_upper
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
    "import WeaklyModularCurvature.Blocks",
    "import WeaklyModularCurvature.Oracle",
    "import WeaklyModularCurvature.Ratio",
    "import WeaklyModularCurvature.Spectral",
    "import WeaklyModularCurvature.Assemble",
    "import WeaklyModularCurvature.Attainment",
    "import WeaklyModularCurvature.Bounds",
    "import WeaklyModularCurvature.Capacity",
    "import WeaklyModularCurvature.CheckBox1",
    "import WeaklyModularCurvature.CheckBox2",
    "import WeaklyModularCurvature.CheckBox3",
    "import WeaklyModularCurvature.CheckLower1",
    "import WeaklyModularCurvature.CheckLower2",
    "import WeaklyModularCurvature.CheckLower3",
    "import WeaklyModularCurvature.CheckMiddle1",
    "import WeaklyModularCurvature.CheckMiddle2",
    "import WeaklyModularCurvature.CheckMiddle3",
    "import WeaklyModularCurvature.CheckOne1",
    "import WeaklyModularCurvature.CheckOne2",
    "import WeaklyModularCurvature.CheckOne3",
    "import WeaklyModularCurvature.Choose",
    "import WeaklyModularCurvature.Comparator",
    "import WeaklyModularCurvature.Converse",
    "import WeaklyModularCurvature.Count",
    "import WeaklyModularCurvature.Cut",
    "import WeaklyModularCurvature.Differences",
    "import WeaklyModularCurvature.Endpoint",
    "import WeaklyModularCurvature.ExactOrders",
    "import WeaklyModularCurvature.Extract",
    "import WeaklyModularCurvature.Fibers",
    "import WeaklyModularCurvature.Geometric",
    "import WeaklyModularCurvature.Grid",
    "import WeaklyModularCurvature.Interpolate",
    "import WeaklyModularCurvature.Labeled",
    "import WeaklyModularCurvature.Materialize",
    "import WeaklyModularCurvature.Necessary",
    "import WeaklyModularCurvature.Orders",
    "import WeaklyModularCurvature.Overlaps",
    "import WeaklyModularCurvature.Panel",
    "import WeaklyModularCurvature.Pattern",
    "import WeaklyModularCurvature.PrefixMinimum",
    "import WeaklyModularCurvature.Projection",
    "import WeaklyModularCurvature.RealizeTile",
    "import WeaklyModularCurvature.Region",
    "import WeaklyModularCurvature.Relabel",
    "import WeaklyModularCurvature.Rescale",
    "import WeaklyModularCurvature.Sample",
    "import WeaklyModularCurvature.Slots",
    "import WeaklyModularCurvature.Stencil",
    "import WeaklyModularCurvature.Table4",
    "import WeaklyModularCurvature.Table5",
    "import WeaklyModularCurvature.Tile",
    "import WeaklyModularCurvature.Trace",
    "import WeaklyModularCurvature.Transfer",
    "import WeaklyModularCurvature.UniformRegion",
    "import WeaklyModularCurvature.UseBox",
    "import WeaklyModularCurvature.UseLower",
    "import WeaklyModularCurvature.UseMiddle",
    "import WeaklyModularCurvature.UseOne",
    "import WeaklyModularCurvature.Value",
    "import WeaklyModularCurvature.Witness",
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
