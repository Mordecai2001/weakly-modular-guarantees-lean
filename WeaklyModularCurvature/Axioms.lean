import WeaklyModularCurvature.Phi
import WeaklyModularCurvature.Cardinality
import WeaklyModularCurvature.SetFunction
import WeaklyModularCurvature.Theorem2
import WeaklyModularCurvature.Corollaries
import WeaklyModularCurvature.TwoBounds
import WeaklyModularCurvature.OneEta
import WeaklyModularCurvature.Classes
import WeaklyModularCurvature.CreditScalar
import WeaklyModularCurvature.Credit
import WeaklyModularCurvature.Joint
import WeaklyModularCurvature.JointTight
import WeaklyModularCurvature.First
import WeaklyModularCurvature.Clipped
import WeaklyModularCurvature.RunExact
import WeaklyModularCurvature.Sharp
import WeaklyModularCurvature.Orbit
import WeaklyModularCurvature.Prefix
import WeaklyModularCurvature.Suffix
import WeaklyModularCurvature.Lottery
import WeaklyModularCurvature.Lift
import WeaklyModularCurvature.Local
import WeaklyModularCurvature.Interaction
import WeaklyModularCurvature.Order4
import WeaklyModularCurvature.Order5
import WeaklyModularCurvature.Seeds
import WeaklyModularCurvature.SeedBox1
import WeaklyModularCurvature.SeedBox2
import WeaklyModularCurvature.SeedBox3
import WeaklyModularCurvature.SeedLower1
import WeaklyModularCurvature.SeedLower2
import WeaklyModularCurvature.SeedLower3
import WeaklyModularCurvature.SeedMiddle1
import WeaklyModularCurvature.SeedMiddle2
import WeaklyModularCurvature.SeedMiddle3
import WeaklyModularCurvature.Separation
import WeaklyModularCurvature.Assemble
import WeaklyModularCurvature.Attainment
import WeaklyModularCurvature.Bounds
import WeaklyModularCurvature.Capacity
import WeaklyModularCurvature.CheckBox1
import WeaklyModularCurvature.CheckBox2
import WeaklyModularCurvature.CheckBox3
import WeaklyModularCurvature.CheckLower1
import WeaklyModularCurvature.CheckLower2
import WeaklyModularCurvature.CheckLower3
import WeaklyModularCurvature.CheckMiddle1
import WeaklyModularCurvature.CheckMiddle2
import WeaklyModularCurvature.CheckMiddle3
import WeaklyModularCurvature.CheckOne1
import WeaklyModularCurvature.CheckOne2
import WeaklyModularCurvature.CheckOne3
import WeaklyModularCurvature.Choose
import WeaklyModularCurvature.Comparator
import WeaklyModularCurvature.Converse
import WeaklyModularCurvature.Count
import WeaklyModularCurvature.Cut
import WeaklyModularCurvature.Differences
import WeaklyModularCurvature.Endpoint
import WeaklyModularCurvature.ExactOrders
import WeaklyModularCurvature.Extract
import WeaklyModularCurvature.Fibers
import WeaklyModularCurvature.Geometric
import WeaklyModularCurvature.Grid
import WeaklyModularCurvature.Interpolate
import WeaklyModularCurvature.Labeled
import WeaklyModularCurvature.Materialize
import WeaklyModularCurvature.Necessary
import WeaklyModularCurvature.Orders
import WeaklyModularCurvature.Overlaps
import WeaklyModularCurvature.Panel
import WeaklyModularCurvature.Pattern
import WeaklyModularCurvature.PrefixMinimum
import WeaklyModularCurvature.Projection
import WeaklyModularCurvature.RealizeTile
import WeaklyModularCurvature.Region
import WeaklyModularCurvature.Relabel
import WeaklyModularCurvature.Rescale
import WeaklyModularCurvature.Sample
import WeaklyModularCurvature.Slots
import WeaklyModularCurvature.Stencil
import WeaklyModularCurvature.Table4
import WeaklyModularCurvature.Table5
import WeaklyModularCurvature.Tile
import WeaklyModularCurvature.Trace
import WeaklyModularCurvature.Transfer
import WeaklyModularCurvature.UniformRegion
import WeaklyModularCurvature.UseBox
import WeaklyModularCurvature.UseLower
import WeaklyModularCurvature.UseMiddle
import WeaklyModularCurvature.UseOne
import WeaklyModularCurvature.Value
import WeaklyModularCurvature.Witness
import WeaklyModularCurvature.Blocks
import WeaklyModularCurvature.Oracle
import WeaklyModularCurvature.Schedule

/-!
# Axiom guard

Every result marked in the paper has its axiom report checked here with `#guard_msgs`.
`lake build` fails if any of them comes to depend on `sorryAx` or on an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. Regenerate with
`python scripts/make_axiom_guard.py` after adding results.
-/

/-- info: 'WeaklyModularCurvature.Blocks.comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.comparisons

/-- info: 'WeaklyModularCurvature.Blocks.dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.dr

/-- info: 'WeaklyModularCurvature.Blocks.eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.eta

/-- info: 'WeaklyModularCurvature.Blocks.joint_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.joint_sandwich

/-- info: 'WeaklyModularCurvature.Blocks.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.limits

/-- info: 'WeaklyModularCurvature.Blocks.marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.marginal

/-- info: 'WeaklyModularCurvature.Blocks.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.normalized

/-- info: 'WeaklyModularCurvature.Blocks.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.sharp

/-- info: 'WeaklyModularCurvature.Blocks.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.total

/-- info: 'WeaklyModularCurvature.Clipped.Data.Cb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.Cb

/-- info: 'WeaklyModularCurvature.Clipped.Data.Cmono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.Cmono

/-- info: 'WeaklyModularCurvature.Clipped.Data.Crun' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.Crun

/-- info: 'WeaklyModularCurvature.Clipped.Data.Hb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.Hb

/-- info: 'WeaklyModularCurvature.Clipped.Data.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.attained

/-- info: 'WeaklyModularCurvature.Clipped.Data.curvs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.curvs

/-- info: 'WeaklyModularCurvature.Clipped.Data.done_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.done_block

/-- info: 'WeaklyModularCurvature.Clipped.Data.f_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.f_zero

/-- info: 'WeaklyModularCurvature.Clipped.Data.fg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.fg

/-- info: 'WeaklyModularCurvature.Clipped.Data.fixed_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.fixed_eq

/-- info: 'WeaklyModularCurvature.Clipped.Data.fixed_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.fixed_gain

/-- info: 'WeaklyModularCurvature.Clipped.Data.fixed_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.fixed_ratio

/-- info: 'WeaklyModularCurvature.Clipped.Data.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.future

/-- info: 'WeaklyModularCurvature.Clipped.Data.gain_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.gain_formula

/-- info: 'WeaklyModularCurvature.Clipped.Data.goal_value' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.goal_value

/-- info: 'WeaklyModularCurvature.Clipped.Data.hO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.hO

/-- info: 'WeaklyModularCurvature.Clipped.Data.hb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.hb

/-- info: 'WeaklyModularCurvature.Clipped.Data.hb1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.hb1

/-- info: 'WeaklyModularCurvature.Clipped.Data.hd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.hd

/-- info: 'WeaklyModularCurvature.Clipped.Data.hit_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.hit_gain

/-- info: 'WeaklyModularCurvature.Clipped.Data.marginal_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.marginal_le

/-- info: 'WeaklyModularCurvature.Clipped.Data.mem_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.mem_run

/-- info: 'WeaklyModularCurvature.Clipped.Data.mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.mono

/-- info: 'WeaklyModularCurvature.Clipped.Data.no_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.no_rows

/-- info: 'WeaklyModularCurvature.Clipped.Data.optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.optimal

/-- info: 'WeaklyModularCurvature.Clipped.Data.ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.ratios

/-- info: 'WeaklyModularCurvature.Clipped.Data.row_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.row_gain

/-- info: 'WeaklyModularCurvature.Clipped.Data.row_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.row_ratio

/-- info: 'WeaklyModularCurvature.Clipped.Data.sum_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.sum_run

/-- info: 'WeaklyModularCurvature.Clipped.Data.val_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.Data.val_bounds

/-- info: 'WeaklyModularCurvature.Clipped.attained_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.attained_of_steps

/-- info: 'WeaklyModularCurvature.Clipped.clipped_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.clipped_attained

/-- info: 'WeaklyModularCurvature.Clipped.discount' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.discount

/-- info: 'WeaklyModularCurvature.Completion.join' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Completion.join

/-- info: 'WeaklyModularCurvature.Completion.last_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Completion.last_block

/-- info: 'WeaklyModularCurvature.F_runA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.F_runA

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.cap

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.free

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.inc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.inc

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.mass

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.next

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.onAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.onAxis

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.pair_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.pair_sound

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.unit_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.unit_gain

/-- info: 'WeaklyModularCurvature.Interaction.add_differences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.add_differences

/-- info: 'WeaklyModularCurvature.Interaction.alt_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.alt_formula

/-- info: 'WeaklyModularCurvature.Interaction.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.apart

/-- info: 'WeaklyModularCurvature.Interaction.append_eval' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.append_eval

/-- info: 'WeaklyModularCurvature.Interaction.at_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.at_round

/-- info: 'WeaklyModularCurvature.Interaction.attained4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.attained4

/-- info: 'WeaklyModularCurvature.Interaction.attained5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.attained5

/-- info: 'WeaklyModularCurvature.Interaction.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.available

/-- info: 'WeaklyModularCurvature.Interaction.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.cancellation

/-- info: 'WeaklyModularCurvature.Interaction.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.chain

/-- info: 'WeaklyModularCurvature.Interaction.coded_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.coded_gain

/-- info: 'WeaklyModularCurvature.Interaction.coded_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.coded_sum

/-- info: 'WeaklyModularCurvature.Interaction.coloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.coloring

/-- info: 'WeaklyModularCurvature.Interaction.combined' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.combined

/-- info: 'WeaklyModularCurvature.Interaction.count_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.count_curvature

/-- info: 'WeaklyModularCurvature.Interaction.count_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.count_mono

/-- info: 'WeaklyModularCurvature.Interaction.count_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.count_ratios

/-- info: 'WeaklyModularCurvature.Interaction.decoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.decoding

/-- info: 'WeaklyModularCurvature.Interaction.diff_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.diff_congr

/-- info: 'WeaklyModularCurvature.Interaction.diff_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.diff_sum

/-- info: 'WeaklyModularCurvature.Interaction.empty_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.empty_point

/-- info: 'WeaklyModularCurvature.Interaction.eval_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.eval_compact

/-- info: 'WeaklyModularCurvature.Interaction.eval_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.eval_split

/-- info: 'WeaklyModularCurvature.Interaction.eval_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.eval_steps

/-- info: 'WeaklyModularCurvature.Interaction.exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.exhaustive

/-- info: 'WeaklyModularCurvature.Interaction.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.extract

/-- info: 'WeaklyModularCurvature.Interaction.free4_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_bound

/-- info: 'WeaklyModularCurvature.Interaction.free4_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_lower

/-- info: 'WeaklyModularCurvature.Interaction.free4_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_ratio

/-- info: 'WeaklyModularCurvature.Interaction.free4_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_rows

/-- info: 'WeaklyModularCurvature.Interaction.free5_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_bound

/-- info: 'WeaklyModularCurvature.Interaction.free5_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_lower

/-- info: 'WeaklyModularCurvature.Interaction.free5_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_ratio

/-- info: 'WeaklyModularCurvature.Interaction.free5_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_rows

/-- info: 'WeaklyModularCurvature.Interaction.goal_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.goal_card

/-- info: 'WeaklyModularCurvature.Interaction.goal_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.goal_index

/-- info: 'WeaklyModularCurvature.Interaction.goal_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.goal_point

/-- info: 'WeaklyModularCurvature.Interaction.grid4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.grid4

/-- info: 'WeaklyModularCurvature.Interaction.grid5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.grid5

/-- info: 'WeaklyModularCurvature.Interaction.group4_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_0

/-- info: 'WeaklyModularCurvature.Interaction.group4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_1

/-- info: 'WeaklyModularCurvature.Interaction.group4_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_10

/-- info: 'WeaklyModularCurvature.Interaction.group4_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_11

/-- info: 'WeaklyModularCurvature.Interaction.group4_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_2

/-- info: 'WeaklyModularCurvature.Interaction.group4_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_3

/-- info: 'WeaklyModularCurvature.Interaction.group4_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_4

/-- info: 'WeaklyModularCurvature.Interaction.group4_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_5

/-- info: 'WeaklyModularCurvature.Interaction.group4_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_6

/-- info: 'WeaklyModularCurvature.Interaction.group4_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_7

/-- info: 'WeaklyModularCurvature.Interaction.group4_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_8

/-- info: 'WeaklyModularCurvature.Interaction.group4_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_9

/-- info: 'WeaklyModularCurvature.Interaction.group5_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_0

/-- info: 'WeaklyModularCurvature.Interaction.group5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_1

/-- info: 'WeaklyModularCurvature.Interaction.group5_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_10

/-- info: 'WeaklyModularCurvature.Interaction.group5_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_11

/-- info: 'WeaklyModularCurvature.Interaction.group5_12' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_12

/-- info: 'WeaklyModularCurvature.Interaction.group5_13' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_13

/-- info: 'WeaklyModularCurvature.Interaction.group5_14' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_14

/-- info: 'WeaklyModularCurvature.Interaction.group5_15' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_15

/-- info: 'WeaklyModularCurvature.Interaction.group5_16' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_16

/-- info: 'WeaklyModularCurvature.Interaction.group5_17' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_17

/-- info: 'WeaklyModularCurvature.Interaction.group5_18' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_18

/-- info: 'WeaklyModularCurvature.Interaction.group5_19' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_19

/-- info: 'WeaklyModularCurvature.Interaction.group5_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_2

/-- info: 'WeaklyModularCurvature.Interaction.group5_20' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_20

/-- info: 'WeaklyModularCurvature.Interaction.group5_21' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_21

/-- info: 'WeaklyModularCurvature.Interaction.group5_22' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_22

/-- info: 'WeaklyModularCurvature.Interaction.group5_23' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_23

/-- info: 'WeaklyModularCurvature.Interaction.group5_24' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_24

/-- info: 'WeaklyModularCurvature.Interaction.group5_25' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_25

/-- info: 'WeaklyModularCurvature.Interaction.group5_26' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_26

/-- info: 'WeaklyModularCurvature.Interaction.group5_27' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_27

/-- info: 'WeaklyModularCurvature.Interaction.group5_3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_3

/-- info: 'WeaklyModularCurvature.Interaction.group5_4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_4

/-- info: 'WeaklyModularCurvature.Interaction.group5_5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_5

/-- info: 'WeaklyModularCurvature.Interaction.group5_6' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_6

/-- info: 'WeaklyModularCurvature.Interaction.group5_7' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_7

/-- info: 'WeaklyModularCurvature.Interaction.group5_8' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_8

/-- info: 'WeaklyModularCurvature.Interaction.group5_9' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_9

/-- info: 'WeaklyModularCurvature.Interaction.induction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.induction_bound

/-- info: 'WeaklyModularCurvature.Interaction.insensitive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.insensitive

/-- info: 'WeaklyModularCurvature.Interaction.is_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.is_nested

/-- info: 'WeaklyModularCurvature.Interaction.labeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.labeled

/-- info: 'WeaklyModularCurvature.Interaction.layout4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.layout4

/-- info: 'WeaklyModularCurvature.Interaction.layout5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.layout5

/-- info: 'WeaklyModularCurvature.Interaction.leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.leaf

/-- info: 'WeaklyModularCurvature.Interaction.local_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.local_rows

/-- info: 'WeaklyModularCurvature.Interaction.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.lower

/-- info: 'WeaklyModularCurvature.Interaction.minimum4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.minimum4

/-- info: 'WeaklyModularCurvature.Interaction.minimum5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.minimum5

/-- info: 'WeaklyModularCurvature.Interaction.mk_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.mk_fibers

/-- info: 'WeaklyModularCurvature.Interaction.no_overlap4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.no_overlap4

/-- info: 'WeaklyModularCurvature.Interaction.no_overlap5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.no_overlap5

/-- info: 'WeaklyModularCurvature.Interaction.optimum4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.optimum4

/-- info: 'WeaklyModularCurvature.Interaction.optimum5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.optimum5

/-- info: 'WeaklyModularCurvature.Interaction.overlap4' does not depend on any axioms -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.overlap4

/-- info: 'WeaklyModularCurvature.Interaction.overlap5' does not depend on any axioms -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.overlap5

/-- info: 'WeaklyModularCurvature.Interaction.overlap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.overlap_bound

/-- info: 'WeaklyModularCurvature.Interaction.pop_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.pop_insert

/-- info: 'WeaklyModularCurvature.Interaction.position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.position

/-- info: 'WeaklyModularCurvature.Interaction.prefix_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.prefix_path

/-- info: 'WeaklyModularCurvature.Interaction.prefix_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.prefix_point

/-- info: 'WeaklyModularCurvature.Interaction.primal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.primal

/-- info: 'WeaklyModularCurvature.Interaction.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.prior

/-- info: 'WeaklyModularCurvature.Interaction.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.realize

/-- info: 'WeaklyModularCurvature.Interaction.referenced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.referenced

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_bound

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_lower

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_ratio

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_rows

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_bound

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_lower

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_ratio

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_rows

/-- info: 'WeaklyModularCurvature.Interaction.separation4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.separation4

/-- info: 'WeaklyModularCurvature.Interaction.separation5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.separation5

/-- info: 'WeaklyModularCurvature.Interaction.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.sound

/-- info: 'WeaklyModularCurvature.Interaction.spend_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.spend_of_run

/-- info: 'WeaklyModularCurvature.Interaction.valid4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.valid4

/-- info: 'WeaklyModularCurvature.Interaction.valid5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.valid5

/-- info: 'WeaklyModularCurvature.Interaction.witness4_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.witness4_run

/-- info: 'WeaklyModularCurvature.Interaction.witness5_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.witness5_run

/-- info: 'WeaklyModularCurvature.JT.block_dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.block_dr

/-- info: 'WeaklyModularCurvature.JT.block_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.block_gain

/-- info: 'WeaklyModularCurvature.JT.block_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.block_mono

/-- info: 'WeaklyModularCurvature.JT.block_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.block_ratio

/-- info: 'WeaklyModularCurvature.JT.cnt_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_add

/-- info: 'WeaklyModularCurvature.JT.cnt_empty' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_empty

/-- info: 'WeaklyModularCurvature.JT.cnt_full' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_full

/-- info: 'WeaklyModularCurvature.JT.cnt_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_gain

/-- info: 'WeaklyModularCurvature.JT.cnt_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_le

/-- info: 'WeaklyModularCurvature.JT.cnt_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_mono

/-- info: 'WeaklyModularCurvature.JT.cnt_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_nonneg

/-- info: 'WeaklyModularCurvature.JT.cnt_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.cnt_sum

/-- info: 'WeaklyModularCurvature.JT.mem_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.mem_batch

/-- info: 'WeaklyModularCurvature.JT.rows_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.rows_card

/-- info: 'WeaklyModularCurvature.JT.shape_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.JT.shape_mono

/-- info: 'WeaklyModularCurvature.Kn_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Kn_ge

/-- info: 'WeaklyModularCurvature.Kn_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Kn_succ

/-- info: 'WeaklyModularCurvature.Oracle.base_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.base_gain

/-- info: 'WeaklyModularCurvature.Oracle.base_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.base_ok

/-- info: 'WeaklyModularCurvature.Oracle.base_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.base_score

/-- info: 'WeaklyModularCurvature.Oracle.bump_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.bump_ok

/-- info: 'WeaklyModularCurvature.Oracle.deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.deterministic

/-- info: 'WeaklyModularCurvature.Oracle.hidden_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.hidden_bounds

/-- info: 'WeaklyModularCurvature.Oracle.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.hit

/-- info: 'WeaklyModularCurvature.Oracle.randomized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.randomized

/-- info: 'WeaklyModularCurvature.Oracle.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.separated

/-- info: 'WeaklyModularCurvature.Oracle.spike_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.spike_gain

/-- info: 'WeaklyModularCurvature.Phi_le_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Phi_le_phi

/-- info: 'WeaklyModularCurvature.PoutSum_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.PoutSum_succ

/-- info: 'WeaklyModularCurvature.Prefix.add_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.add_blocks

/-- info: 'WeaklyModularCurvature.Prefix.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.average

/-- info: 'WeaklyModularCurvature.Prefix.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.batch

/-- info: 'WeaklyModularCurvature.Prefix.bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.bounds_iff

/-- info: 'WeaklyModularCurvature.Prefix.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.charged

/-- info: 'WeaklyModularCurvature.Prefix.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.complete

/-- info: 'WeaklyModularCurvature.Prefix.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.cut

/-- info: 'WeaklyModularCurvature.Prefix.excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.excess

/-- info: 'WeaklyModularCurvature.Prefix.fixed_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.fixed_pattern

/-- info: 'WeaklyModularCurvature.Prefix.grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.grows

/-- info: 'WeaklyModularCurvature.Prefix.inside_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.inside_cost

/-- info: 'WeaklyModularCurvature.Prefix.mean_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.mean_le

/-- info: 'WeaklyModularCurvature.Prefix.minimum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.minimum_iff

/-- info: 'WeaklyModularCurvature.Prefix.past_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.past_mem

/-- info: 'WeaklyModularCurvature.Prefix.price_at_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.price_at_minimum

/-- info: 'WeaklyModularCurvature.Prefix.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.project

/-- info: 'WeaklyModularCurvature.Prefix.relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.relabel

/-- info: 'WeaklyModularCurvature.Prefix.remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.remaining

/-- info: 'WeaklyModularCurvature.Prefix.repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.repair

/-- info: 'WeaklyModularCurvature.Prefix.reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.reserve

/-- info: 'WeaklyModularCurvature.Prefix.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.restrict

/-- info: 'WeaklyModularCurvature.Prefix.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.slope

/-- info: 'WeaklyModularCurvature.Prefix.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.suffix

/-- info: 'WeaklyModularCurvature.Prefix.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.weighted

/-- info: 'WeaklyModularCurvature.RunExact.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.attained

/-- info: 'WeaklyModularCurvature.RunExact.best_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.best_constants

/-- info: 'WeaklyModularCurvature.RunExact.delta_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.delta_phi

/-- info: 'WeaklyModularCurvature.RunExact.lower_power' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.lower_power

/-- info: 'WeaklyModularCurvature.RunExact.mem_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.mem_batch

/-- info: 'WeaklyModularCurvature.RunExact.rows_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.rows_card

/-- info: 'WeaklyModularCurvature.RunExact.sharp_drop' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.sharp_drop

/-- info: 'WeaklyModularCurvature.RunExact.sum_opt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.sum_opt

/-- info: 'WeaklyModularCurvature.RunExact.sum_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.sum_round

/-- info: 'WeaklyModularCurvature.Schedule.G_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.G_eq

/-- info: 'WeaklyModularCurvature.Schedule.G_equal_sizes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.G_equal_sizes

/-- info: 'WeaklyModularCurvature.Schedule.G_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.G_front

/-- info: 'WeaklyModularCurvature.Schedule.G_le_front' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.G_le_front

/-- info: 'WeaklyModularCurvature.Schedule.attain_A' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.attain_A

/-- info: 'WeaklyModularCurvature.Schedule.attain_B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.attain_B

/-- info: 'WeaklyModularCurvature.Schedule.attain_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.attain_le_one

/-- info: 'WeaklyModularCurvature.Schedule.attain_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.attain_mono

/-- info: 'WeaklyModularCurvature.Schedule.backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.backward

/-- info: 'WeaklyModularCurvature.Schedule.base_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.base_bounds

/-- info: 'WeaklyModularCurvature.Schedule.best_schedule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.best_schedule

/-- info: 'WeaklyModularCurvature.Schedule.batch_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.batch_gain

/-- info: 'WeaklyModularCurvature.Schedule.bracket_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.bracket_facts

/-- info: 'WeaklyModularCurvature.Schedule.card_label' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.card_label

/-- info: 'WeaklyModularCurvature.Schedule.card_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.card_run

/-- info: 'WeaklyModularCurvature.Schedule.cover_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.cover_bounds

/-- info: 'WeaklyModularCurvature.Schedule.cover_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.cover_mono

/-- info: 'WeaklyModularCurvature.Schedule.cover_runA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.cover_runA

/-- info: 'WeaklyModularCurvature.Schedule.decay_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.decay_bounds

/-- info: 'WeaklyModularCurvature.Schedule.first_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.first_bounds

/-- info: 'WeaklyModularCurvature.Schedule.front_pos' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.front_pos

/-- info: 'WeaklyModularCurvature.Schedule.front_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.front_sum

/-- info: 'WeaklyModularCurvature.Schedule.gain_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.gain_block

/-- info: 'WeaklyModularCurvature.Schedule.gain_runA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.gain_runA

/-- info: 'WeaklyModularCurvature.Schedule.gain_top' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.gain_top

/-- info: 'WeaklyModularCurvature.Schedule.gam_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.gam_bounds

/-- info: 'WeaklyModularCurvature.Schedule.height_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.height_bounds

/-- info: 'WeaklyModularCurvature.Schedule.height_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.height_mono

/-- info: 'WeaklyModularCurvature.Schedule.height_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.height_step

/-- info: 'WeaklyModularCurvature.Schedule.height_step_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.height_step_facts

/-- info: 'WeaklyModularCurvature.Schedule.height_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.height_zero

/-- info: 'WeaklyModularCurvature.Schedule.len_le_tail' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.len_le_tail

/-- info: 'WeaklyModularCurvature.Schedule.mem_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.mem_block

/-- info: 'WeaklyModularCurvature.Schedule.mem_runA_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.mem_runA_block

/-- info: 'WeaklyModularCurvature.Schedule.num_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.num_block

/-- info: 'WeaklyModularCurvature.Schedule.num_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.num_insert

/-- info: 'WeaklyModularCurvature.Schedule.num_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.num_mono

/-- info: 'WeaklyModularCurvature.Schedule.num_runA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.num_runA

/-- info: 'WeaklyModularCurvature.Schedule.occ_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.occ_bounds

/-- info: 'WeaklyModularCurvature.Schedule.occ_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.occ_mono

/-- info: 'WeaklyModularCurvature.Schedule.pot_last' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.pot_last

/-- info: 'WeaklyModularCurvature.Schedule.pot_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.pot_le_one

/-- info: 'WeaklyModularCurvature.Schedule.pot_mul_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.pot_mul_le

/-- info: 'WeaklyModularCurvature.Schedule.pot_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.pot_nonneg

/-- info: 'WeaklyModularCurvature.Schedule.pot_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.pot_shift

/-- info: 'WeaklyModularCurvature.Schedule.pot_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.pot_succ

/-- info: 'WeaklyModularCurvature.Schedule.pot_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.pot_zero

/-- info: 'WeaklyModularCurvature.Schedule.power_shift' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.power_shift

/-- info: 'WeaklyModularCurvature.Schedule.ratio_of_inverse_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.ratio_of_inverse_curvature

/-- info: 'WeaklyModularCurvature.Schedule.run_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.run_mono

/-- info: 'WeaklyModularCurvature.Schedule.schedule_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.schedule_attained

/-- info: 'WeaklyModularCurvature.Schedule.schedule_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.schedule_bound

/-- info: 'WeaklyModularCurvature.Schedule.schedule_bound_local' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.schedule_bound_local

/-- info: 'WeaklyModularCurvature.Schedule.schedule_bound_of_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.schedule_bound_of_ratio

/-- info: 'WeaklyModularCurvature.Schedule.step_real' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.step_real

/-- info: 'WeaklyModularCurvature.Schedule.sum_split' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.sum_split

/-- info: 'WeaklyModularCurvature.Schedule.tail_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.tail_succ

/-- info: 'WeaklyModularCurvature.Schedule.union_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.union_gain

/-- info: 'WeaklyModularCurvature.Schedule.weight_anti' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.weight_anti

/-- info: 'WeaklyModularCurvature.Schedule.weight_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.weight_bounds

/-- info: 'WeaklyModularCurvature.Schedule.weight_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Schedule.weight_sum

/-- info: 'WeaklyModularCurvature.Triples.Base.Hb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.Hb

/-- info: 'WeaklyModularCurvature.Triples.Base.hO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.hO

/-- info: 'WeaklyModularCurvature.Triples.Base.hd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.hd

/-- info: 'WeaklyModularCurvature.Triples.Base.row_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.row_gain

/-- info: 'WeaklyModularCurvature.Triples.Base.row_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.row_ratio

/-- info: 'WeaklyModularCurvature.Triples.Base.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.valid

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.c_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.c_le

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.compare

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.each

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.h_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.h_le

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.linear

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.msum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.msum

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.quadle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.quadle

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.ratio

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.read4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.read4

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.realize

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.twoline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.twoline

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.valid_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.valid_row

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.vm

/-- info: 'WeaklyModularCurvature.Triples.O_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.O_card

/-- info: 'WeaklyModularCurvature.Triples.Panel.bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.bot

/-- info: 'WeaklyModularCurvature.Triples.Panel.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.low

/-- info: 'WeaklyModularCurvature.Triples.Panel.marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.marginal

/-- info: 'WeaklyModularCurvature.Triples.Panel.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.valid

/-- info: 'WeaklyModularCurvature.Triples.Q_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Q_card

/-- info: 'WeaklyModularCurvature.Triples.Q_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Q_mem

/-- info: 'WeaklyModularCurvature.Triples.blend_nn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.blend_nn

/-- info: 'WeaklyModularCurvature.Triples.capG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.capG

/-- info: 'WeaklyModularCurvature.Triples.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.combine

/-- info: 'WeaklyModularCurvature.Triples.consumption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.consumption

/-- info: 'WeaklyModularCurvature.Triples.crude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.crude

/-- info: 'WeaklyModularCurvature.Triples.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.decode

/-- info: 'WeaklyModularCurvature.Triples.digits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.digits

/-- info: 'WeaklyModularCurvature.Triples.effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.effective

/-- info: 'WeaklyModularCurvature.Triples.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.endpoint

/-- info: 'WeaklyModularCurvature.Triples.force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.force

/-- info: 'WeaklyModularCurvature.Triples.four_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.four_load

/-- info: 'WeaklyModularCurvature.Triples.from_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.from_tiles

/-- info: 'WeaklyModularCurvature.Triples.fund_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.fund_one

/-- info: 'WeaklyModularCurvature.Triples.fund_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.fund_two

/-- info: 'WeaklyModularCurvature.Triples.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.future

/-- info: 'WeaklyModularCurvature.Triples.gain_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.gain_number

/-- info: 'WeaklyModularCurvature.Triples.geo_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geo_clip

/-- info: 'WeaklyModularCurvature.Triples.geo_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geo_pos

/-- info: 'WeaklyModularCurvature.Triples.geom_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geom_phi

/-- info: 'WeaklyModularCurvature.Triples.geometric_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geometric_lower

/-- info: 'WeaklyModularCurvature.Triples.lab_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.lab_inj

/-- info: 'WeaklyModularCurvature.Triples.long_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.long_capacity

/-- info: 'WeaklyModularCurvature.Triples.lottery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.lottery

/-- info: 'WeaklyModularCurvature.Triples.lower_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.lower_k

/-- info: 'WeaklyModularCurvature.Triples.mix_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.mix_valid

/-- info: 'WeaklyModularCurvature.Triples.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.mixed

/-- info: 'WeaklyModularCurvature.Triples.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.move

/-- info: 'WeaklyModularCurvature.Triples.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.nested

/-- info: 'WeaklyModularCurvature.Triples.noO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.noO

/-- info: 'WeaklyModularCurvature.Triples.ns' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.ns

/-- info: 'WeaklyModularCurvature.Triples.one_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.one_capacity

/-- info: 'WeaklyModularCurvature.Triples.one_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.one_scale

/-- info: 'WeaklyModularCurvature.Triples.pos_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_lt

/-- info: 'WeaklyModularCurvature.Triples.pos_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_mono

/-- info: 'WeaklyModularCurvature.Triples.pos_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_small

/-- info: 'WeaklyModularCurvature.Triples.pos_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_succ

/-- info: 'WeaklyModularCurvature.Triples.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.position

/-- info: 'WeaklyModularCurvature.Triples.power_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.power_floor

/-- info: 'WeaklyModularCurvature.Triples.prefix_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.prefix_witness

/-- info: 'WeaklyModularCurvature.Triples.prior_dis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.prior_dis

/-- info: 'WeaklyModularCurvature.Triples.region_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.region_cases

/-- info: 'WeaklyModularCurvature.Triples.rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.rescale

/-- info: 'WeaklyModularCurvature.Triples.room_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.room_key

/-- info: 'WeaklyModularCurvature.Triples.run_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.run_number

/-- info: 'WeaklyModularCurvature.Triples.sample_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sample_copy

/-- info: 'WeaklyModularCurvature.Triples.sample_of_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sample_of_tile

/-- info: 'WeaklyModularCurvature.Triples.select_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.select_one

/-- info: 'WeaklyModularCurvature.Triples.select_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.select_two

/-- info: 'WeaklyModularCurvature.Triples.sharp_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sharp_endpoint

/-- info: 'WeaklyModularCurvature.Triples.short_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.short_capacity

/-- info: 'WeaklyModularCurvature.Triples.single_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.single_limit

/-- info: 'WeaklyModularCurvature.Triples.space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.space

/-- info: 'WeaklyModularCurvature.Triples.sum_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sum_number

/-- info: 'WeaklyModularCurvature.Triples.telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.telescope

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_checked

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_row2

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_checked

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row0

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row1

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row2

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row3

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row4

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row5

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row6

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row7

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_row8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_row8

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_checked

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row0

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row1

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row10

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row11

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row12

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row13

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row14' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row14

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row15' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row15

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row16

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row17' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row17

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row18' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row18

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row19' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row19

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row2

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row20' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row20

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row21' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row21

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row22' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row22

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row23' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row23

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row24' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row24

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row25' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row25

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row26' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row26

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row3

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row4

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row5

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row6

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row7

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row8

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row9

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_checked

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_row2

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_checked

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row0

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row1

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row2

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row3

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row4

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row5

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row6

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row7

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_row8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_row8

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_checked

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row0

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row1

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row10

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row11

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row12

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row13

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row14' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row14

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row15' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row15

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row16

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row17' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row17

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row18' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row18

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row19' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row19

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row2

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row20' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row20

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row21' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row21

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row22' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row22

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row23' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row23

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row24' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row24

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row25' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row25

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row26' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row26

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row3

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row4

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row5

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row6

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row7

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row8

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row9

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_checked

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_row2

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_checked

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row0

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row1

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row2

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row3

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row4

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row5

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row6

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row7

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_row8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_row8

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_checked

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row0

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row1

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row10

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row11

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row12

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row13

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row14' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row14

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row15' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row15

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row16

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row17' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row17

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row18' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row18

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row19' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row19

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row2

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row20' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row20

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row21' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row21

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row22' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row22

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row23' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row23

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row24' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row24

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row25' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row25

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row26' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row26

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row3

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row4

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row5

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row6

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row7

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row8

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row9

/-- info: 'WeaklyModularCurvature.Triples.tileOne1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne1_checked

/-- info: 'WeaklyModularCurvature.Triples.tileOne1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileOne1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileOne2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne2_checked

/-- info: 'WeaklyModularCurvature.Triples.tileOne2_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne2_row0

/-- info: 'WeaklyModularCurvature.Triples.tileOne2_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne2_row1

/-- info: 'WeaklyModularCurvature.Triples.tileOne2_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne2_row2

/-- info: 'WeaklyModularCurvature.Triples.tileOne2_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne2_row3

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_checked

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row0

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row1

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row2

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row3

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row4

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row5

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row6

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_row7

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_checked

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row0

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row1

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row2

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row3

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row4

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row5

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row6

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_row7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_row7

/-- info: 'WeaklyModularCurvature.Triples.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.trace

/-- info: 'WeaklyModularCurvature.Triples.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.transfer

/-- info: 'WeaklyModularCurvature.Triples.triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.triangle

/-- info: 'WeaklyModularCurvature.Triples.two_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.two_capacity

/-- info: 'WeaklyModularCurvature.Triples.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.uniform

/-- info: 'WeaklyModularCurvature.Triples.uniform_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.uniform_minimum

/-- info: 'WeaklyModularCurvature.Triples.uniform_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.uniform_witness

/-- info: 'WeaklyModularCurvature.Triples.usetileBox1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileBox1

/-- info: 'WeaklyModularCurvature.Triples.usetileBox2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileBox2

/-- info: 'WeaklyModularCurvature.Triples.usetileBox3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileBox3

/-- info: 'WeaklyModularCurvature.Triples.usetileLower1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileLower1

/-- info: 'WeaklyModularCurvature.Triples.usetileLower2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileLower2

/-- info: 'WeaklyModularCurvature.Triples.usetileLower3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileLower3

/-- info: 'WeaklyModularCurvature.Triples.usetileMiddle1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileMiddle1

/-- info: 'WeaklyModularCurvature.Triples.usetileMiddle2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileMiddle2

/-- info: 'WeaklyModularCurvature.Triples.usetileMiddle3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileMiddle3

/-- info: 'WeaklyModularCurvature.Triples.usetileOne1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileOne1

/-- info: 'WeaklyModularCurvature.Triples.usetileOne2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileOne2

/-- info: 'WeaklyModularCurvature.Triples.usetileOne3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileOne3

/-- info: 'WeaklyModularCurvature.Triples.usetileOne3B' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.usetileOne3B

/-- info: 'WeaklyModularCurvature.Triples.weaker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.weaker

/-- info: 'WeaklyModularCurvature.card_runA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.card_runA

/-- info: 'WeaklyModularCurvature.chain_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.chain_sum_le

/-- info: 'WeaklyModularCurvature.completion_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.completion_optimal

/-- info: 'WeaklyModularCurvature.credit_a_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.credit_a_facts

/-- info: 'WeaklyModularCurvature.curv_accum_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.curv_accum_run

/-- info: 'WeaklyModularCurvature.curvature_step_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.curvature_step_credit_run

/-- info: 'WeaklyModularCurvature.firstLine_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.firstLine_bounds

/-- info: 'WeaklyModularCurvature.firstLine_spec' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.firstLine_spec

/-- info: 'WeaklyModularCurvature.firstY_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.firstY_bounds

/-- info: 'WeaklyModularCurvature.firstY_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.firstY_one

/-- info: 'WeaklyModularCurvature.firstY_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.firstY_succ

/-- info: 'WeaklyModularCurvature.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_bound

/-- info: 'WeaklyModularCurvature.first_bound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_bound_run

/-- info: 'WeaklyModularCurvature.first_compare_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_compare_step

/-- info: 'WeaklyModularCurvature.first_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_dominates

/-- info: 'WeaklyModularCurvature.first_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_facts

/-- info: 'WeaklyModularCurvature.first_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_overlap

/-- info: 'WeaklyModularCurvature.first_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_rigidity

/-- info: 'WeaklyModularCurvature.gain_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gain_nonneg

/-- info: 'WeaklyModularCurvature.gamma_of_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gamma_of_beta

/-- info: 'WeaklyModularCurvature.gap_bound_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_bound_credit_run

/-- info: 'WeaklyModularCurvature.gap_credit_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_credit_scalar

/-- info: 'WeaklyModularCurvature.gap_upper_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_upper_run

/-- info: 'WeaklyModularCurvature.greedy_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.greedy_sum

/-- info: 'WeaklyModularCurvature.inv_accum_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inv_accum_start

/-- info: 'WeaklyModularCurvature.inv_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inv_first

/-- info: 'WeaklyModularCurvature.inverse_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inverse_floor

/-- info: 'WeaklyModularCurvature.jointY_ge_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.jointY_ge_max

/-- info: 'WeaklyModularCurvature.jointY_ge_max_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.jointY_ge_max_Phi

/-- info: 'WeaklyModularCurvature.jointY_ge_phi_a' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.jointY_ge_phi_a

/-- info: 'WeaklyModularCurvature.jointY_ge_phi_b' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.jointY_ge_phi_b

/-- info: 'WeaklyModularCurvature.jointY_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.jointY_succ

/-- info: 'WeaklyModularCurvature.joint_bound_ge_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_bound_ge_credit

/-- info: 'WeaklyModularCurvature.joint_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_step

/-- info: 'WeaklyModularCurvature.key_ineq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.key_ineq

/-- info: 'WeaklyModularCurvature.mm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.mm_le

/-- info: 'WeaklyModularCurvature.mm_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.mm_nonneg

/-- info: 'WeaklyModularCurvature.one_round_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.one_round_credit

/-- info: 'WeaklyModularCurvature.phi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_bounds

/-- info: 'WeaklyModularCurvature.phi_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_key

/-- info: 'WeaklyModularCurvature.phi_step_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_step_facts

/-- info: 'WeaklyModularCurvature.phi_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_succ

/-- info: 'WeaklyModularCurvature.phi_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_zero

/-- info: 'WeaklyModularCurvature.pow_sub_pow_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.pow_sub_pow_ge

/-- info: 'WeaklyModularCurvature.round_basic_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_basic_run

/-- info: 'WeaklyModularCurvature.round_ineqs_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_ineqs_credit_run

/-- info: 'WeaklyModularCurvature.round_ineqs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_ineqs_run

/-- info: 'WeaklyModularCurvature.runA_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runA_succ

/-- info: 'WeaklyModularCurvature.runCurvStart_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runCurvStart_of

/-- info: 'WeaklyModularCurvature.runInvCurvStart_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runInvCurvStart_of

/-- info: 'WeaklyModularCurvature.runSubmodRatio_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runSubmodRatio_of

/-- info: 'WeaklyModularCurvature.runSuperadd_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runSuperadd_of

/-- info: 'WeaklyModularCurvature.set_curv_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.set_curv_gen

/-- info: 'WeaklyModularCurvature.set_inv_curv_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.set_inv_curv_gen

/-- info: 'WeaklyModularCurvature.step_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.step_bounds

/-- info: 'WeaklyModularCurvature.submodRatio_of_DR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.submodRatio_of_DR

/-- info: 'WeaklyModularCurvature.suffix_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.suffix_credit

/-- info: 'WeaklyModularCurvature.superadd_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.superadd_first

/-- info: 'WeaklyModularCurvature.superadd_step_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.superadd_step_credit_run

/-- info: 'WeaklyModularCurvature.supermodRatio_of_DR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.supermodRatio_of_DR

/-- info: 'WeaklyModularCurvature.supermod_floor_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.supermod_floor_run

/-- info: 'WeaklyModularCurvature.theorem1_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit

/-- info: 'WeaklyModularCurvature.theorem1_credit_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_Phi

/-- info: 'WeaklyModularCurvature.theorem1_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_run

/-- info: 'WeaklyModularCurvature.theorem1_credit_run_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_run_Phi

/-- info: 'WeaklyModularCurvature.theorem2_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit

/-- info: 'WeaklyModularCurvature.theorem2_credit_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_Phi

/-- info: 'WeaklyModularCurvature.theorem2_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_run

/-- info: 'WeaklyModularCurvature.theorem2_credit_run_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_run_Phi
