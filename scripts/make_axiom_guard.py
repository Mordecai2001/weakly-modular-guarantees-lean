"""Generate WeaklyModularCurvature/Axioms.lean: one `#guard_msgs` check per marked result.

Run from the lean/ folder. It prints the axioms of every name, refuses anything beyond
Lean's three standard axioms, and writes the guard file with the exact messages.
"""
import os
import re
import subprocess
import sys

NAMES = """
Blocks.comparisons
Blocks.dr
Blocks.eta
Blocks.joint_sandwich
Blocks.limits
Blocks.marginal
Blocks.normalized
Blocks.sharp
Blocks.total
Clipped.Data.Cb
Clipped.Data.Cmono
Clipped.Data.Crun
Clipped.Data.Hb
Clipped.Data.attained
Clipped.Data.curvs
Clipped.Data.done_block
Clipped.Data.f_zero
Clipped.Data.fg
Clipped.Data.fixed_eq
Clipped.Data.fixed_gain
Clipped.Data.fixed_ratio
Clipped.Data.future
Clipped.Data.gain_formula
Clipped.Data.goal_value
Clipped.Data.hO
Clipped.Data.hb
Clipped.Data.hb1
Clipped.Data.hd
Clipped.Data.hit_gain
Clipped.Data.marginal_le
Clipped.Data.mem_run
Clipped.Data.mono
Clipped.Data.no_rows
Clipped.Data.optimal
Clipped.Data.ratios
Clipped.Data.row_gain
Clipped.Data.row_ratio
Clipped.Data.sum_run
Clipped.Data.val_bounds
Clipped.attained_of_steps
Clipped.clipped_attained
Clipped.discount
Completion.join
Completion.last_block
F_runA
Interaction.Fibers.cap
Interaction.Fibers.free
Interaction.Fibers.inc
Interaction.Fibers.mass
Interaction.Fibers.next
Interaction.Fibers.onAxis
Interaction.Fibers.pair_sound
Interaction.Fibers.unit_gain
Interaction.add_differences
Interaction.alt_formula
Interaction.apart
Interaction.append_eval
Interaction.at_round
Interaction.attained4
Interaction.attained5
Interaction.available
Interaction.cancellation
Interaction.chain
Interaction.coded_gain
Interaction.coded_sum
Interaction.coloring
Interaction.combined
Interaction.count_curvature
Interaction.count_mono
Interaction.count_ratios
Interaction.decoding
Interaction.diff_congr
Interaction.diff_sum
Interaction.empty_point
Interaction.eval_compact
Interaction.eval_split
Interaction.eval_steps
Interaction.exhaustive
Interaction.extract
Interaction.free4_bound
Interaction.free4_lower
Interaction.free4_ratio
Interaction.free4_rows
Interaction.free5_bound
Interaction.free5_lower
Interaction.free5_ratio
Interaction.free5_rows
Interaction.goal_card
Interaction.goal_index
Interaction.goal_point
Interaction.grid4
Interaction.grid5
Interaction.group4_0
Interaction.group4_1
Interaction.group4_10
Interaction.group4_11
Interaction.group4_2
Interaction.group4_3
Interaction.group4_4
Interaction.group4_5
Interaction.group4_6
Interaction.group4_7
Interaction.group4_8
Interaction.group4_9
Interaction.group5_0
Interaction.group5_1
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
Interaction.group5_2
Interaction.group5_20
Interaction.group5_21
Interaction.group5_22
Interaction.group5_23
Interaction.group5_24
Interaction.group5_25
Interaction.group5_26
Interaction.group5_27
Interaction.group5_3
Interaction.group5_4
Interaction.group5_5
Interaction.group5_6
Interaction.group5_7
Interaction.group5_8
Interaction.group5_9
Interaction.induction_bound
Interaction.insensitive
Interaction.is_nested
Interaction.labeled
Interaction.layout4
Interaction.layout5
Interaction.leaf
Interaction.local_rows
Interaction.lower
Interaction.minimum4
Interaction.minimum5
Interaction.mk_fibers
Interaction.no_overlap4
Interaction.no_overlap5
Interaction.optimum4
Interaction.optimum5
Interaction.overlap4
Interaction.overlap5
Interaction.overlap_bound
Interaction.pop_insert
Interaction.position
Interaction.prefix_path
Interaction.prefix_point
Interaction.primal
Interaction.prior
Interaction.realize
Interaction.referenced
Interaction.restricted4_bound
Interaction.restricted4_lower
Interaction.restricted4_ratio
Interaction.restricted4_rows
Interaction.restricted5_bound
Interaction.restricted5_lower
Interaction.restricted5_ratio
Interaction.restricted5_rows
Interaction.separation4
Interaction.separation5
Interaction.sound
Interaction.spend_of_run
Interaction.valid4
Interaction.valid5
Interaction.witness4_run
Interaction.witness5_run
JT.block_dr
JT.block_gain
JT.block_mono
JT.block_ratio
JT.cnt_add
JT.cnt_empty
JT.cnt_full
JT.cnt_gain
JT.cnt_le
JT.cnt_mono
JT.cnt_nonneg
JT.cnt_sum
JT.mem_batch
JT.rows_card
JT.shape_mono
Kn_ge
Kn_succ
Oracle.base_gain
Oracle.base_ok
Oracle.base_score
Oracle.bump_ok
Oracle.deterministic
Oracle.hidden_bounds
Oracle.hit
Oracle.randomized
Oracle.separated
Oracle.spike_gain
Phi_le_phi
PoutSum_succ
Prefix.add_blocks
Prefix.average
Prefix.batch
Prefix.bounds_iff
Prefix.charged
Prefix.complete
Prefix.cut
Prefix.excess
Prefix.fixed_pattern
Prefix.grows
Prefix.inside_cost
Prefix.mean_le
Prefix.minimum_iff
Prefix.past_mem
Prefix.price_at_minimum
Prefix.project
Prefix.relabel
Prefix.remaining
Prefix.repair
Prefix.reserve
Prefix.restrict
Prefix.slope
Prefix.suffix
Prefix.weighted
RunExact.attained
RunExact.best_constants
RunExact.delta_phi
RunExact.lower_power
RunExact.mem_batch
RunExact.rows_card
RunExact.sharp_drop
RunExact.sum_opt
RunExact.sum_round
Schedule.G_eq
Schedule.G_equal_sizes
Schedule.G_front
Schedule.G_le_front
Schedule.attain_A
Schedule.attain_B
Schedule.attain_le_one
Schedule.attain_mono
Schedule.backward
Schedule.base_bounds
Schedule.best_schedule
Schedule.batch_gain
Schedule.bracket_facts
Schedule.card_label
Schedule.card_run
Schedule.cover_bounds
Schedule.cover_mono
Schedule.cover_runA
Schedule.decay_bounds
Schedule.first_bounds
Schedule.front_pos
Schedule.front_sum
Schedule.gain_block
Schedule.gain_runA
Schedule.gain_top
Schedule.gam_bounds
Schedule.height_bounds
Schedule.height_mono
Schedule.height_step
Schedule.height_step_facts
Schedule.height_zero
Schedule.len_le_tail
Schedule.mem_block
Schedule.mem_runA_block
Schedule.num_block
Schedule.num_insert
Schedule.num_mono
Schedule.num_runA
Schedule.occ_bounds
Schedule.occ_mono
Schedule.pot_last
Schedule.pot_le_one
Schedule.pot_mul_le
Schedule.pot_nonneg
Schedule.pot_shift
Schedule.pot_succ
Schedule.pot_zero
Schedule.power_shift
Schedule.ratio_of_inverse_curvature
Schedule.run_mono
Schedule.schedule_attained
Schedule.schedule_bound
Schedule.schedule_bound_local
Schedule.schedule_bound_of_ratio
Schedule.step_real
Schedule.sum_split
Schedule.tail_succ
Schedule.union_gain
Schedule.weight_anti
Schedule.weight_bounds
Schedule.weight_sum
Triples.Base.Hb
Triples.Base.hO
Triples.Base.hd
Triples.Base.row_gain
Triples.Base.row_ratio
Triples.Base.valid
Triples.Box.Point.c_le
Triples.Box.Point.compare
Triples.Box.Point.each
Triples.Box.Point.h_le
Triples.Box.Point.linear
Triples.Box.Point.msum
Triples.Box.Point.quadle
Triples.Box.Point.ratio
Triples.Box.Point.read4
Triples.Box.Point.realize
Triples.Box.Point.twoline
Triples.Box.Point.valid_row
Triples.Box.Point.vm
Triples.O_card
Triples.Panel.bot
Triples.Panel.low
Triples.Panel.marginal
Triples.Panel.valid
Triples.Q_card
Triples.Q_mem
Triples.blend_nn
Triples.capG
Triples.combine
Triples.consumption
Triples.crude
Triples.decode
Triples.digits
Triples.effective
Triples.endpoint
Triples.force
Triples.four_load
Triples.from_tiles
Triples.fund_one
Triples.fund_two
Triples.future
Triples.gain_number
Triples.geo_clip
Triples.geo_pos
Triples.geom_phi
Triples.geometric_lower
Triples.lab_inj
Triples.long_capacity
Triples.lottery
Triples.lower_k
Triples.mix_valid
Triples.mixed
Triples.move
Triples.nested
Triples.noO
Triples.ns
Triples.one_capacity
Triples.one_scale
Triples.pos_lt
Triples.pos_mono
Triples.pos_small
Triples.pos_succ
Triples.position
Triples.power_floor
Triples.prefix_witness
Triples.prior_dis
Triples.region_cases
Triples.rescale
Triples.room_key
Triples.run_number
Triples.sample_copy
Triples.sample_of_tile
Triples.select_one
Triples.select_two
Triples.sharp_endpoint
Triples.short_capacity
Triples.single_limit
Triples.space
Triples.sum_number
Triples.telescope
Triples.tileBox1_checked
Triples.tileBox1_row0
Triples.tileBox1_row1
Triples.tileBox1_row2
Triples.tileBox2_checked
Triples.tileBox2_row0
Triples.tileBox2_row1
Triples.tileBox2_row2
Triples.tileBox2_row3
Triples.tileBox2_row4
Triples.tileBox2_row5
Triples.tileBox2_row6
Triples.tileBox2_row7
Triples.tileBox2_row8
Triples.tileBox3_checked
Triples.tileBox3_row0
Triples.tileBox3_row1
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
Triples.tileBox3_row2
Triples.tileBox3_row20
Triples.tileBox3_row21
Triples.tileBox3_row22
Triples.tileBox3_row23
Triples.tileBox3_row24
Triples.tileBox3_row25
Triples.tileBox3_row26
Triples.tileBox3_row3
Triples.tileBox3_row4
Triples.tileBox3_row5
Triples.tileBox3_row6
Triples.tileBox3_row7
Triples.tileBox3_row8
Triples.tileBox3_row9
Triples.tileLower1_checked
Triples.tileLower1_row0
Triples.tileLower1_row1
Triples.tileLower1_row2
Triples.tileLower2_checked
Triples.tileLower2_row0
Triples.tileLower2_row1
Triples.tileLower2_row2
Triples.tileLower2_row3
Triples.tileLower2_row4
Triples.tileLower2_row5
Triples.tileLower2_row6
Triples.tileLower2_row7
Triples.tileLower2_row8
Triples.tileLower3_checked
Triples.tileLower3_row0
Triples.tileLower3_row1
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
Triples.tileLower3_row2
Triples.tileLower3_row20
Triples.tileLower3_row21
Triples.tileLower3_row22
Triples.tileLower3_row23
Triples.tileLower3_row24
Triples.tileLower3_row25
Triples.tileLower3_row26
Triples.tileLower3_row3
Triples.tileLower3_row4
Triples.tileLower3_row5
Triples.tileLower3_row6
Triples.tileLower3_row7
Triples.tileLower3_row8
Triples.tileLower3_row9
Triples.tileMiddle1_checked
Triples.tileMiddle1_row0
Triples.tileMiddle1_row1
Triples.tileMiddle1_row2
Triples.tileMiddle2_checked
Triples.tileMiddle2_row0
Triples.tileMiddle2_row1
Triples.tileMiddle2_row2
Triples.tileMiddle2_row3
Triples.tileMiddle2_row4
Triples.tileMiddle2_row5
Triples.tileMiddle2_row6
Triples.tileMiddle2_row7
Triples.tileMiddle2_row8
Triples.tileMiddle3_checked
Triples.tileMiddle3_row0
Triples.tileMiddle3_row1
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
Triples.tileMiddle3_row2
Triples.tileMiddle3_row20
Triples.tileMiddle3_row21
Triples.tileMiddle3_row22
Triples.tileMiddle3_row23
Triples.tileMiddle3_row24
Triples.tileMiddle3_row25
Triples.tileMiddle3_row26
Triples.tileMiddle3_row3
Triples.tileMiddle3_row4
Triples.tileMiddle3_row5
Triples.tileMiddle3_row6
Triples.tileMiddle3_row7
Triples.tileMiddle3_row8
Triples.tileMiddle3_row9
Triples.tileOne1_checked
Triples.tileOne1_row0
Triples.tileOne1_row1
Triples.tileOne2_checked
Triples.tileOne2_row0
Triples.tileOne2_row1
Triples.tileOne2_row2
Triples.tileOne2_row3
Triples.tileOne3B_checked
Triples.tileOne3B_row0
Triples.tileOne3B_row1
Triples.tileOne3B_row2
Triples.tileOne3B_row3
Triples.tileOne3B_row4
Triples.tileOne3B_row5
Triples.tileOne3B_row6
Triples.tileOne3B_row7
Triples.tileOne3_checked
Triples.tileOne3_row0
Triples.tileOne3_row1
Triples.tileOne3_row2
Triples.tileOne3_row3
Triples.tileOne3_row4
Triples.tileOne3_row5
Triples.tileOne3_row6
Triples.tileOne3_row7
Triples.trace
Triples.transfer
Triples.triangle
Triples.two_capacity
Triples.uniform
Triples.uniform_minimum
Triples.uniform_witness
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
Triples.weaker
card_runA
chain_sum_le
completion_optimal
credit_a_facts
curv_accum_run
curvature_step_credit_run
firstLine_bounds
firstLine_spec
firstY_bounds
firstY_one
firstY_succ
first_bound
first_bound_run
first_compare_step
first_dominates
first_facts
first_overlap
first_rigidity
gain_nonneg
gamma_of_beta
gap_bound_credit_run
gap_credit_scalar
gap_upper_run
greedy_sum
inv_accum_start
inv_first
inverse_floor
jointY_ge_max
jointY_ge_max_Phi
jointY_ge_phi_a
jointY_ge_phi_b
jointY_succ
joint_bound_ge_credit
joint_step
key_ineq
mm_le
mm_nonneg
one_round_credit
phi_bounds
phi_key
phi_step_facts
phi_succ
phi_zero
pow_sub_pow_ge
round_basic_run
round_ineqs_credit_run
round_ineqs_run
runA_succ
runCurvStart_of
runInvCurvStart_of
runSubmodRatio_of
runSuperadd_of
set_curv_gen
set_inv_curv_gen
step_bounds
submodRatio_of_DR
suffix_credit
superadd_first
superadd_step_credit_run
supermodRatio_of_DR
supermod_floor_run
theorem1_credit
theorem1_credit_Phi
theorem1_credit_run
theorem1_credit_run_Phi
theorem2_credit
theorem2_credit_Phi
theorem2_credit_run
theorem2_credit_run_Phi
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
    "import WeaklyModularCurvature.Phi",
    "import WeaklyModularCurvature.Cardinality",
    "import WeaklyModularCurvature.SetFunction",
    "import WeaklyModularCurvature.Theorem2",
    "import WeaklyModularCurvature.Corollaries",
    "import WeaklyModularCurvature.TwoBounds",
    "import WeaklyModularCurvature.OneEta",
    "import WeaklyModularCurvature.Classes",
    "import WeaklyModularCurvature.CreditScalar",
    "import WeaklyModularCurvature.Credit",
    "import WeaklyModularCurvature.Joint",
    "import WeaklyModularCurvature.JointTight",
    "import WeaklyModularCurvature.First",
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
    "import WeaklyModularCurvature.Blocks",
    "import WeaklyModularCurvature.Oracle",
    "import WeaklyModularCurvature.Schedule",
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
