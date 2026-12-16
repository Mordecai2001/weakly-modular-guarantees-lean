import WeaklyModularCurvature.Facts
import WeaklyModularCurvature.Classes
import WeaklyModularCurvature.Examples
import WeaklyModularCurvature.Known
import WeaklyModularCurvature.OneEta
import WeaklyModularCurvature.Joint
import WeaklyModularCurvature.JointTight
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
import WeaklyModularCurvature.Blocks
import WeaklyModularCurvature.Oracle
import WeaklyModularCurvature.Ratio
import WeaklyModularCurvature.Spectral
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

/-!
# Axiom guard

Every result marked in the paper has its axiom report checked here with `#guard_msgs`.
`lake build` fails if any of them comes to depend on `sorryAx` or on an axiom beyond
`propext`, `Classical.choice` and `Quot.sound`. Regenerate with
`python scripts/make_axiom_guard.py` after adding results.
-/

/-- info: 'WeaklyModularCurvature.gain_nonneg' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gain_nonneg

/-- info: 'WeaklyModularCurvature.chain_rule' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.chain_rule

/-- info: 'WeaklyModularCurvature.telescoping' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.telescoping

/-- info: 'WeaklyModularCurvature.submod_set_iff_DR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.submod_set_iff_DR

/-- info: 'WeaklyModularCurvature.submodRatio_of_DR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.submodRatio_of_DR

/-- info: 'WeaklyModularCurvature.supermodRatio_of_DR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.supermodRatio_of_DR

/-- info: 'WeaklyModularCurvature.submodRatio_of_all' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.submodRatio_of_all

/-- info: 'WeaklyModularCurvature.eta_one_of_q1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.eta_one_of_q1

/-- info: 'WeaklyModularCurvature.supermod_global_restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.supermod_global_restrict

/-- info: 'WeaklyModularCurvature.generalized_curvature_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.generalized_curvature_iff

/-- info: 'WeaklyModularCurvature.inverse_curvature_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inverse_curvature_iff

/-- info: 'WeaklyModularCurvature.gamma_of_beta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gamma_of_beta

/-- info: 'WeaklyModularCurvature.set_inv_curv_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.set_inv_curv_gen

/-- info: 'WeaklyModularCurvature.set_inv_curv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.set_inv_curv

/-- info: 'WeaklyModularCurvature.Examples.complementary_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Examples.complementary_pair

/-- info: 'WeaklyModularCurvature.Examples.redundant_pair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Examples.redundant_pair

/-- info: 'WeaklyModularCurvature.Examples.redundant_superadd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Examples.redundant_superadd

/-- info: 'WeaklyModularCurvature.Examples.redundant_total_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Examples.redundant_total_curvature

/-- info: 'WeaklyModularCurvature.trapF_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.trapF_gain

/-- info: 'WeaklyModularCurvature.trapF_alpha_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.trapF_alpha_zero

/-- info: 'WeaklyModularCurvature.trapF_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.trapF_mono

/-- info: 'WeaklyModularCurvature.trap_greedy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.trap_greedy

/-- info: 'WeaklyModularCurvature.trap_batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.trap_batch

/-- info: 'WeaklyModularCurvature.trap_parameters' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.trap_parameters

/-- info: 'WeaklyModularCurvature.F1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.F1

/-- info: 'WeaklyModularCurvature.F2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.F2

/-- info: 'WeaklyModularCurvature.F3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.F3

/-- info: 'WeaklyModularCurvature.gap_recursion_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_recursion_gap

/-- info: 'WeaklyModularCurvature.curvature_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.curvature_step

/-- info: 'WeaklyModularCurvature.averaging_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.averaging_step

/-- info: 'WeaklyModularCurvature.batch_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.batch_step

/-- info: 'WeaklyModularCurvature.superadd_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.superadd_step

/-- info: 'WeaklyModularCurvature.total_curvature_dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.total_curvature_dr

/-- info: 'WeaklyModularCurvature.known_nwf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.known_nwf

/-- info: 'WeaklyModularCurvature.known_cc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.known_cc

/-- info: 'WeaklyModularCurvature.known_dk' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.known_dk

/-- info: 'WeaklyModularCurvature.known_bian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.known_bian

/-- info: 'WeaklyModularCurvature.known_bogunovic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.known_bogunovic

/-- info: 'WeaklyModularCurvature.known_sakaue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.known_sakaue

/-- info: 'WeaklyModularCurvature.known_sakaue_submodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.known_sakaue_submodular

/-- info: 'WeaklyModularCurvature.recover_bian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.recover_bian

/-- info: 'WeaklyModularCurvature.recover_jmm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.recover_jmm

/-- info: 'WeaklyModularCurvature.submodRatio_one_of_submodular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.submodRatio_one_of_submodular

/-- info: 'WeaklyModularCurvature.theorem1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1

/-- info: 'WeaklyModularCurvature.theorem1_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_exp

/-- info: 'WeaklyModularCurvature.theorem1_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_Phi

/-- info: 'WeaklyModularCurvature.theorem1_no_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_no_overlap

/-- info: 'WeaklyModularCurvature.theorem2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2

/-- info: 'WeaklyModularCurvature.theorem2_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_Phi

/-- info: 'WeaklyModularCurvature.theorem2_no_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_no_overlap

/-- info: 'WeaklyModularCurvature.four_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter

/-- info: 'WeaklyModularCurvature.four_parameter_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter_exp

/-- info: 'WeaklyModularCurvature.Phi_le_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Phi_le_phi

/-- info: 'WeaklyModularCurvature.gap_recursion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_recursion

/-- info: 'WeaklyModularCurvature.no_overlap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.no_overlap

/-- info: 'WeaklyModularCurvature.F_runA' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.F_runA

/-- info: 'WeaklyModularCurvature.Out_eq_of_disjoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Out_eq_of_disjoint

/-- info: 'WeaklyModularCurvature.Kn_ge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Kn_ge

/-- info: 'WeaklyModularCurvature.greedy_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.greedy_sum

/-- info: 'WeaklyModularCurvature.curv_accum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.curv_accum

/-- info: 'WeaklyModularCurvature.inv_accum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inv_accum

/-- info: 'WeaklyModularCurvature.superadd_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.superadd_bound

/-- info: 'WeaklyModularCurvature.round_ineqs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_ineqs

/-- info: 'WeaklyModularCurvature.round_ineq_aprime' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_ineq_aprime

/-- info: 'WeaklyModularCurvature.one_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.one_round

/-- info: 'WeaklyModularCurvature.one_round_g' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.one_round_g

/-- info: 'WeaklyModularCurvature.phi_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_succ

/-- info: 'WeaklyModularCurvature.phi_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_bounds

/-- info: 'WeaklyModularCurvature.phi_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_key

/-- info: 'WeaklyModularCurvature.step_abstract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.step_abstract

/-- info: 'WeaklyModularCurvature.suffix_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.suffix_step

/-- info: 'WeaklyModularCurvature.theorem1_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_scalar

/-- info: 'WeaklyModularCurvature.weaklyModular_of_DR' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.weaklyModular_of_DR

/-- info: 'WeaklyModularCurvature.weaklyModular_of_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.weaklyModular_of_curvature

/-- info: 'WeaklyModularCurvature.theorem1_wm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_wm

/-- info: 'WeaklyModularCurvature.runSubmodRatio_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runSubmodRatio_of

/-- info: 'WeaklyModularCurvature.runSupermodRatio_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runSupermodRatio_of

/-- info: 'WeaklyModularCurvature.runCurvature_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runCurvature_of

/-- info: 'WeaklyModularCurvature.runInvCurvature_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runInvCurvature_of

/-- info: 'WeaklyModularCurvature.runSuperadd_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.runSuperadd_of

/-- info: 'WeaklyModularCurvature.set_curv_gen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.set_curv_gen

/-- info: 'WeaklyModularCurvature.set_inv_curv_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.set_inv_curv_run

/-- info: 'WeaklyModularCurvature.curv_accum_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.curv_accum_run

/-- info: 'WeaklyModularCurvature.inv_accum_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inv_accum_run

/-- info: 'WeaklyModularCurvature.superadd_bound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.superadd_bound_run

/-- info: 'WeaklyModularCurvature.round_ineqs_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_ineqs_run

/-- info: 'WeaklyModularCurvature.round_ineq_aprime_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_ineq_aprime_run

/-- info: 'WeaklyModularCurvature.batch_step_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.batch_step_run

/-- info: 'WeaklyModularCurvature.no_overlap_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.no_overlap_run

/-- info: 'WeaklyModularCurvature.theorem1_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_run

/-- info: 'WeaklyModularCurvature.theorem1_run_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_run_Phi

/-- info: 'WeaklyModularCurvature.theorem1_no_overlap_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_no_overlap_run

/-- info: 'WeaklyModularCurvature.theorem2_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_run

/-- info: 'WeaklyModularCurvature.theorem2_run_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_run_Phi

/-- info: 'WeaklyModularCurvature.theorem2_no_overlap_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_no_overlap_run

/-- info: 'WeaklyModularCurvature.four_parameter_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter_run

/-- info: 'WeaklyModularCurvature.four_parameter_run_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter_run_exp

/-- info: 'WeaklyModularCurvature.theorem1_one_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_one_eta

/-- info: 'WeaklyModularCurvature.theorem1_one_eta_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_one_eta_exp

/-- info: 'WeaklyModularCurvature.theorem2_one_eta_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_one_eta_run

/-- info: 'WeaklyModularCurvature.theorem2_one_eta_run_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_one_eta_run_Phi

/-- info: 'WeaklyModularCurvature.theorem2_one_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_one_eta

/-- info: 'WeaklyModularCurvature.theorem2_one_eta_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_one_eta_Phi

/-- info: 'WeaklyModularCurvature.four_parameter_one_eta_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter_one_eta_run

/-- info: 'WeaklyModularCurvature.four_parameter_one_eta_run_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter_one_eta_run_exp

/-- info: 'WeaklyModularCurvature.four_parameter_one_eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter_one_eta

/-- info: 'WeaklyModularCurvature.four_parameter_one_eta_exp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.four_parameter_one_eta_exp

/-- info: 'WeaklyModularCurvature.gap_recursion_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_recursion_credit

/-- info: 'WeaklyModularCurvature.one_round_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.one_round_credit

/-- info: 'WeaklyModularCurvature.suffix_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.suffix_credit

/-- info: 'WeaklyModularCurvature.gap_credit_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_credit_scalar

/-- info: 'WeaklyModularCurvature.phi_anti_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_anti_c

/-- info: 'WeaklyModularCurvature.phi_mono_x' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.phi_mono_x

/-- info: 'WeaklyModularCurvature.Phi_anti_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Phi_anti_c

/-- info: 'WeaklyModularCurvature.chain_sum_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.chain_sum_le

/-- info: 'WeaklyModularCurvature.curvature_step_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.curvature_step_credit_run

/-- info: 'WeaklyModularCurvature.curvature_step_credit_disjoint_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.curvature_step_credit_disjoint_run

/-- info: 'WeaklyModularCurvature.inv_accum_start' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inv_accum_start

/-- info: 'WeaklyModularCurvature.superadd_step_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.superadd_step_credit_run

/-- info: 'WeaklyModularCurvature.round_basic_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_basic_run

/-- info: 'WeaklyModularCurvature.gap_upper_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_upper_run

/-- info: 'WeaklyModularCurvature.round_ineqs_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.round_ineqs_credit_run

/-- info: 'WeaklyModularCurvature.gap_bound_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.gap_bound_credit_run

/-- info: 'WeaklyModularCurvature.credit_a_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.credit_a_facts

/-- info: 'WeaklyModularCurvature.theorem1_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_run

/-- info: 'WeaklyModularCurvature.theorem1_credit_run_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_run_Phi

/-- info: 'WeaklyModularCurvature.theorem1_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit

/-- info: 'WeaklyModularCurvature.theorem1_credit_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_Phi

/-- info: 'WeaklyModularCurvature.supermod_floor_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.supermod_floor_run

/-- info: 'WeaklyModularCurvature.theorem1_credit_max_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_max_run

/-- info: 'WeaklyModularCurvature.theorem1_credit_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_max

/-- info: 'WeaklyModularCurvature.theorem1_credit_floor_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_floor_run

/-- info: 'WeaklyModularCurvature.theorem2_credit_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_run

/-- info: 'WeaklyModularCurvature.theorem2_credit_run_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_run_Phi

/-- info: 'WeaklyModularCurvature.theorem2_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit

/-- info: 'WeaklyModularCurvature.theorem2_credit_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_Phi

/-- info: 'WeaklyModularCurvature.credit_a_le_alpha' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.credit_a_le_alpha

/-- info: 'WeaklyModularCurvature.theorem1_credit_ge_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_ge_old

/-- info: 'WeaklyModularCurvature.theorem1_credit_Phi_ge_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_Phi_ge_old

/-- info: 'WeaklyModularCurvature.beta_le_old_c' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.beta_le_old_c

/-- info: 'WeaklyModularCurvature.theorem2_credit_ge_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_ge_old

/-- info: 'WeaklyModularCurvature.theorem2_credit_Phi_ge_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem2_credit_Phi_ge_old

/-- info: 'WeaklyModularCurvature.theorem1_credit_max_ge_old' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.theorem1_credit_max_ge_old

/-- info: 'WeaklyModularCurvature.jointY_ge_max' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.jointY_ge_max

/-- info: 'WeaklyModularCurvature.jointY_ge_max_Phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.jointY_ge_max_Phi

/-- info: 'WeaklyModularCurvature.joint_step' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_step

/-- info: 'WeaklyModularCurvature.joint_scalar' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_scalar

/-- info: 'WeaklyModularCurvature.joint_bound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_bound_run

/-- info: 'WeaklyModularCurvature.joint_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_bound

/-- info: 'WeaklyModularCurvature.joint_bound_ge_credit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_bound_ge_credit

/-- info: 'WeaklyModularCurvature.joint_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.joint_attained

/-- info: 'WeaklyModularCurvature.superadd_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.superadd_first

/-- info: 'WeaklyModularCurvature.first_rigidity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_rigidity

/-- info: 'WeaklyModularCurvature.first_facts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_facts

/-- info: 'WeaklyModularCurvature.first_bound_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_bound_run

/-- info: 'WeaklyModularCurvature.first_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_bound

/-- info: 'WeaklyModularCurvature.first_dominates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_dominates

/-- info: 'WeaklyModularCurvature.first_strict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_strict

/-- info: 'WeaklyModularCurvature.first_beta_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_beta_zero

/-- info: 'WeaklyModularCurvature.first_example' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_example

/-- info: 'WeaklyModularCurvature.first_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.first_cut

/-- info: 'WeaklyModularCurvature.baseline_cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.baseline_cut

/-- info: 'WeaklyModularCurvature.Clipped.attained_of_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.attained_of_steps

/-- info: 'WeaklyModularCurvature.Clipped.clipped_attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Clipped.clipped_attained

/-- info: 'WeaklyModularCurvature.inverse_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.inverse_floor

/-- info: 'WeaklyModularCurvature.pair_backward' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.pair_backward

/-- info: 'WeaklyModularCurvature.interior_infeasible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.interior_infeasible

/-- info: 'WeaklyModularCurvature.sharp_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.sharp_cuts

/-- info: 'WeaklyModularCurvature.completion_optimal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.completion_optimal

/-- info: 'WeaklyModularCurvature.RunExact.best_constants' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.best_constants

/-- info: 'WeaklyModularCurvature.RunExact.attained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.RunExact.attained

/-- info: 'WeaklyModularCurvature.Orbit.counts_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Orbit.counts_iff

/-- info: 'WeaklyModularCurvature.Orbit.equal_counts_perm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Orbit.equal_counts_perm

/-- info: 'WeaklyModularCurvature.Completion.last_block' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Completion.last_block

/-- info: 'WeaklyModularCurvature.Completion.extend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Completion.extend

/-- info: 'WeaklyModularCurvature.Prefix.excess' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.excess

/-- info: 'WeaklyModularCurvature.Prefix.mean_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.mean_le

/-- info: 'WeaklyModularCurvature.Prefix.repair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.repair

/-- info: 'WeaklyModularCurvature.Prefix.exact_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.exact_projection

/-- info: 'WeaklyModularCurvature.Prefix.add_blocks' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.add_blocks

/-- info: 'WeaklyModularCurvature.Prefix.suffix' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.suffix

/-- info: 'WeaklyModularCurvature.Triples.move' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.move

/-- info: 'WeaklyModularCurvature.Triples.lottery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.lottery

/-- info: 'WeaklyModularCurvature.Triples.mix_valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.mix_valid

/-- info: 'WeaklyModularCurvature.Triples.combine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.combine

/-- info: 'WeaklyModularCurvature.Triples.telescope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.telescope

/-- info: 'WeaklyModularCurvature.Triples.attain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.attain

/-- info: 'WeaklyModularCurvature.Triples.mixed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.mixed

/-- info: 'WeaklyModularCurvature.Triples.triangle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.triangle

/-- info: 'WeaklyModularCurvature.Triples.corners' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.corners

/-- info: 'WeaklyModularCurvature.Triples.long_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.long_capacity

/-- info: 'WeaklyModularCurvature.Triples.short_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.short_capacity

/-- info: 'WeaklyModularCurvature.Triples.endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.endpoint

/-- info: 'WeaklyModularCurvature.Triples.one_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.one_scale

/-- info: 'WeaklyModularCurvature.Interaction.cancellation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.cancellation

/-- info: 'WeaklyModularCurvature.Interaction.diff_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.diff_sum

/-- info: 'WeaklyModularCurvature.Interaction.obstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.obstruction

/-- info: 'WeaklyModularCurvature.Interaction.sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.sound

/-- info: 'WeaklyModularCurvature.Interaction.lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.lower

/-- info: 'WeaklyModularCurvature.Interaction.free4_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_lower

/-- info: 'WeaklyModularCurvature.Interaction.free5_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_lower

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_lower

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_lower

/-- info: 'WeaklyModularCurvature.Seeds.boxPaths1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxPaths1

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice1_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice1_0

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice1_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice1_1

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice1_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice1_2

/-- info: 'WeaklyModularCurvature.Seeds.boxPaths2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxPaths2

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_0

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_1

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_2

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_3

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_4

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_5

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_6

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_7

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice2_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice2_8

/-- info: 'WeaklyModularCurvature.Seeds.boxPaths3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxPaths3

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_0

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_1

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_2

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_3

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_4

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_5

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_6

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_7

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_8

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_9

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_10

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_11

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_12

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_13

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_14' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_14

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_15' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_15

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_16

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_17' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_17

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_18' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_18

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_19' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_19

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_20' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_20

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_21' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_21

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_22' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_22

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_23' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_23

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_24' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_24

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_25' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_25

/-- info: 'WeaklyModularCurvature.Seeds.boxSlice3_26' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.boxSlice3_26

/-- info: 'WeaklyModularCurvature.Seeds.lowerPaths1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerPaths1

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice1_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice1_0

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice1_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice1_1

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice1_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice1_2

/-- info: 'WeaklyModularCurvature.Seeds.lowerPaths2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerPaths2

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_0

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_1

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_2

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_3

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_4

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_5

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_6

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_7

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice2_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice2_8

/-- info: 'WeaklyModularCurvature.Seeds.lowerPaths3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerPaths3

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_0

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_1

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_2

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_3

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_4

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_5

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_6

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_7

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_8

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_9

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_10

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_11

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_12

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_13

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_14' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_14

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_15' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_15

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_16

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_17' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_17

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_18' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_18

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_19' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_19

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_20' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_20

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_21' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_21

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_22' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_22

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_23' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_23

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_24' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_24

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_25' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_25

/-- info: 'WeaklyModularCurvature.Seeds.lowerSlice3_26' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.lowerSlice3_26

/-- info: 'WeaklyModularCurvature.Seeds.middlePaths1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middlePaths1

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice1_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice1_0

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice1_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice1_1

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice1_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice1_2

/-- info: 'WeaklyModularCurvature.Seeds.middlePaths2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middlePaths2

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_0

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_1

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_2

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_3

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_4

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_5

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_6

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_7

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice2_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice2_8

/-- info: 'WeaklyModularCurvature.Seeds.middlePaths3' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middlePaths3

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_0

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_1

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_2

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_3' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_3

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_4

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_5

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_6' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_6

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_7' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_7

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_8' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_8

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_9' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_9

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_10' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_10

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_11' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_11

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_12' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_12

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_13' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_13

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_14' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_14

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_15' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_15

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_16' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_16

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_17' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_17

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_18' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_18

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_19' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_19

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_20' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_20

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_21' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_21

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_22' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_22

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_23' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_23

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_24' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_24

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_25' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_25

/-- info: 'WeaklyModularCurvature.Seeds.middleSlice3_26' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Seeds.middleSlice3_26

/-- info: 'WeaklyModularCurvature.Interaction.free4_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_ratio

/-- info: 'WeaklyModularCurvature.Interaction.free5_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_ratio

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_ratio

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_ratio

/-- info: 'WeaklyModularCurvature.Triples.prefix_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.prefix_witness

/-- info: 'WeaklyModularCurvature.Triples.weaker' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.weaker

/-- info: 'WeaklyModularCurvature.Triples.from_tiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.from_tiles

/-- info: 'WeaklyModularCurvature.Prefix.reserve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.reserve

/-- info: 'WeaklyModularCurvature.Prefix.bounds_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.bounds_iff

/-- info: 'WeaklyModularCurvature.Prefix.price_at_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.price_at_minimum

/-- info: 'WeaklyModularCurvature.Triples.crude' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.crude

/-- info: 'WeaklyModularCurvature.Triples.two_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.two_capacity

/-- info: 'WeaklyModularCurvature.Triples.one_capacity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.one_capacity

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_row2

/-- info: 'WeaklyModularCurvature.Triples.tileBox1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox1_checked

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

/-- info: 'WeaklyModularCurvature.Triples.tileBox2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox2_checked

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row0

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row1

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_row2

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

/-- info: 'WeaklyModularCurvature.Triples.tileBox3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileBox3_checked

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_row2

/-- info: 'WeaklyModularCurvature.Triples.tileLower1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower1_checked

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

/-- info: 'WeaklyModularCurvature.Triples.tileLower2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower2_checked

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row0

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row1

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_row2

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

/-- info: 'WeaklyModularCurvature.Triples.tileLower3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileLower3_checked

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_row2

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle1_checked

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

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle2_checked

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row0

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row1

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_row2' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_row2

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

/-- info: 'WeaklyModularCurvature.Triples.tileMiddle3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileMiddle3_checked

/-- info: 'WeaklyModularCurvature.Triples.tileOne1_row0' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne1_row0

/-- info: 'WeaklyModularCurvature.Triples.tileOne1_row1' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne1_row1

/-- info: 'WeaklyModularCurvature.Triples.tileOne1_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne1_checked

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

/-- info: 'WeaklyModularCurvature.Triples.tileOne2_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne2_checked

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

/-- info: 'WeaklyModularCurvature.Triples.tileOne3_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3_checked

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

/-- info: 'WeaklyModularCurvature.Triples.tileOne3B_checked' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.tileOne3B_checked

/-- info: 'WeaklyModularCurvature.Triples.select_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.select_two

/-- info: 'WeaklyModularCurvature.Triples.select_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.select_one

/-- info: 'WeaklyModularCurvature.Triples.ns' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.ns

/-- info: 'WeaklyModularCurvature.Triples.fund_two' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.fund_two

/-- info: 'WeaklyModularCurvature.Triples.fund_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.fund_one

/-- info: 'WeaklyModularCurvature.Triples.Base.hd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.hd

/-- info: 'WeaklyModularCurvature.Triples.Base.hO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.hO

/-- info: 'WeaklyModularCurvature.Triples.Base.Hb' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.Hb

/-- info: 'WeaklyModularCurvature.Triples.Base.row_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.row_gain

/-- info: 'WeaklyModularCurvature.Triples.Base.row_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.row_ratio

/-- info: 'WeaklyModularCurvature.Triples.Base.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Base.valid

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.unit_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.unit_gain

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.mass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.mass

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.pair_sound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.pair_sound

/-- info: 'WeaklyModularCurvature.Interaction.referenced' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.referenced

/-- info: 'WeaklyModularCurvature.Interaction.primal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.primal

/-- info: 'WeaklyModularCurvature.Prefix.remaining' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.remaining

/-- info: 'WeaklyModularCurvature.Prefix.batch' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.batch

/-- info: 'WeaklyModularCurvature.Prefix.charged' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.charged

/-- info: 'WeaklyModularCurvature.Prefix.project' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.project

/-- info: 'WeaklyModularCurvature.Prefix.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.cut

/-- info: 'WeaklyModularCurvature.Interaction.eval_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.eval_compact

/-- info: 'WeaklyModularCurvature.Interaction.alt_formula' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.alt_formula

/-- info: 'WeaklyModularCurvature.Interaction.diff_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.diff_congr

/-- info: 'WeaklyModularCurvature.Interaction.add_differences' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.add_differences

/-- info: 'WeaklyModularCurvature.Triples.force' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.force

/-- info: 'WeaklyModularCurvature.Triples.sharp_endpoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sharp_endpoint

/-- info: 'WeaklyModularCurvature.Interaction.optimum4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.optimum4

/-- info: 'WeaklyModularCurvature.Interaction.minimum4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.minimum4

/-- info: 'WeaklyModularCurvature.Interaction.optimum5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.optimum5

/-- info: 'WeaklyModularCurvature.Interaction.minimum5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.minimum5

/-- info: 'WeaklyModularCurvature.Interaction.apart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.apart

/-- info: 'WeaklyModularCurvature.Interaction.mk_fibers' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.mk_fibers

/-- info: 'WeaklyModularCurvature.Interaction.empty_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.empty_point

/-- info: 'WeaklyModularCurvature.Interaction.goal_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.goal_point

/-- info: 'WeaklyModularCurvature.Interaction.prefix_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.prefix_point

/-- info: 'WeaklyModularCurvature.Interaction.layout4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.layout4

/-- info: 'WeaklyModularCurvature.Interaction.layout5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.layout5

/-- info: 'WeaklyModularCurvature.Interaction.chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.chain

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.cap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.cap

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.onAxis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.onAxis

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.free' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.free

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.inc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.inc

/-- info: 'WeaklyModularCurvature.Interaction.Fibers.next' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.Fibers.next

/-- info: 'WeaklyModularCurvature.Triples.geo_clip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geo_clip

/-- info: 'WeaklyModularCurvature.Triples.geo_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geo_pos

/-- info: 'WeaklyModularCurvature.Interaction.eval_steps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.eval_steps

/-- info: 'WeaklyModularCurvature.Interaction.local_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.local_rows

/-- info: 'WeaklyModularCurvature.Interaction.count_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.count_mono

/-- info: 'WeaklyModularCurvature.Interaction.count_curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.count_curvature

/-- info: 'WeaklyModularCurvature.Interaction.count_ratios' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.count_ratios

/-- info: 'WeaklyModularCurvature.Interaction.grid4' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.grid4

/-- info: 'WeaklyModularCurvature.Interaction.grid5' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.grid5

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.vm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.vm

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.twoline' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.twoline

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.linear' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.linear

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.quadle' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.quadle

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.c_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.c_le

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.h_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.h_le

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.compare' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.compare

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.ratio

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.msum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.msum

/-- info: 'WeaklyModularCurvature.Interaction.pop_insert' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.pop_insert

/-- info: 'WeaklyModularCurvature.Interaction.available' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.available

/-- info: 'WeaklyModularCurvature.Interaction.decoding' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.decoding

/-- info: 'WeaklyModularCurvature.Interaction.is_nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.is_nested

/-- info: 'WeaklyModularCurvature.Interaction.coded_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.coded_gain

/-- info: 'WeaklyModularCurvature.Interaction.coded_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.coded_sum

/-- info: 'WeaklyModularCurvature.Interaction.labeled' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.labeled

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.valid_row' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.valid_row

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.read4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.read4

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.each' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.each

/-- info: 'WeaklyModularCurvature.Triples.Box.Point.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Box.Point.realize

/-- info: 'WeaklyModularCurvature.Interaction.separation4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.separation4

/-- info: 'WeaklyModularCurvature.Interaction.no_overlap4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.no_overlap4

/-- info: 'WeaklyModularCurvature.Interaction.separation5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.separation5

/-- info: 'WeaklyModularCurvature.Interaction.no_overlap5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.no_overlap5

/-- info: 'WeaklyModularCurvature.Interaction.extract' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.extract

/-- info: 'WeaklyModularCurvature.Interaction.exhaustive' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.exhaustive

/-- info: 'WeaklyModularCurvature.Interaction.induction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.induction_bound

/-- info: 'WeaklyModularCurvature.Interaction.overlap_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.overlap_bound

/-- info: 'WeaklyModularCurvature.Interaction.overlap4' does not depend on any axioms -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.overlap4

/-- info: 'WeaklyModularCurvature.Interaction.overlap5' does not depend on any axioms -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.overlap5

/-- info: 'WeaklyModularCurvature.Triples.Panel.marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.marginal

/-- info: 'WeaklyModularCurvature.Triples.Panel.low' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.low

/-- info: 'WeaklyModularCurvature.Triples.Panel.bot' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.bot

/-- info: 'WeaklyModularCurvature.Triples.Panel.valid' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Panel.valid

/-- info: 'WeaklyModularCurvature.Prefix.inside_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.inside_cost

/-- info: 'WeaklyModularCurvature.Prefix.fixed_pattern' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.fixed_pattern

/-- info: 'WeaklyModularCurvature.Prefix.minimum_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.minimum_iff

/-- info: 'WeaklyModularCurvature.Prefix.grows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.grows

/-- info: 'WeaklyModularCurvature.Prefix.past_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.past_mem

/-- info: 'WeaklyModularCurvature.Prefix.slope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.slope

/-- info: 'WeaklyModularCurvature.Prefix.complete' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.complete

/-- info: 'WeaklyModularCurvature.Triples.position' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.position

/-- info: 'WeaklyModularCurvature.Triples.sample_of_tile' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sample_of_tile

/-- info: 'WeaklyModularCurvature.Triples.power_floor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.power_floor

/-- info: 'WeaklyModularCurvature.Triples.region_cases' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.region_cases

/-- info: 'WeaklyModularCurvature.Triples.consumption' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.consumption

/-- info: 'WeaklyModularCurvature.Triples.four_load' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.four_load

/-- info: 'WeaklyModularCurvature.Triples.single_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.single_limit

/-- info: 'WeaklyModularCurvature.Prefix.restrict' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.restrict

/-- info: 'WeaklyModularCurvature.Prefix.relabel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.relabel

/-- info: 'WeaklyModularCurvature.Prefix.weighted' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.weighted

/-- info: 'WeaklyModularCurvature.Prefix.average' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Prefix.average

/-- info: 'WeaklyModularCurvature.Triples.lower_k' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.lower_k

/-- info: 'WeaklyModularCurvature.Triples.rescale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.rescale

/-- info: 'WeaklyModularCurvature.Triples.uniform' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.uniform

/-- info: 'WeaklyModularCurvature.Triples.sample_copy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sample_copy

/-- info: 'WeaklyModularCurvature.Triples.lab_inj' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.lab_inj

/-- info: 'WeaklyModularCurvature.Triples.O_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.O_card

/-- info: 'WeaklyModularCurvature.Triples.Q_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Q_card

/-- info: 'WeaklyModularCurvature.Triples.Q_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.Q_mem

/-- info: 'WeaklyModularCurvature.Triples.trace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.trace

/-- info: 'WeaklyModularCurvature.Triples.noO' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.noO

/-- info: 'WeaklyModularCurvature.Triples.future' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.future

/-- info: 'WeaklyModularCurvature.Triples.prior_dis' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.prior_dis

/-- info: 'WeaklyModularCurvature.Triples.pos_mono' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_mono

/-- info: 'WeaklyModularCurvature.Triples.pos_succ' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_succ

/-- info: 'WeaklyModularCurvature.Triples.pos_small' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_small

/-- info: 'WeaklyModularCurvature.Triples.pos_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.pos_lt

/-- info: 'WeaklyModularCurvature.Triples.room_key' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.room_key

/-- info: 'WeaklyModularCurvature.Triples.run_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.run_number

/-- info: 'WeaklyModularCurvature.Interaction.free4_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_rows

/-- info: 'WeaklyModularCurvature.Interaction.free4_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free4_bound

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_rows

/-- info: 'WeaklyModularCurvature.Interaction.restricted4_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted4_bound

/-- info: 'WeaklyModularCurvature.Interaction.group4_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_0

/-- info: 'WeaklyModularCurvature.Interaction.group4_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_1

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

/-- info: 'WeaklyModularCurvature.Interaction.group4_10' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_10

/-- info: 'WeaklyModularCurvature.Interaction.group4_11' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group4_11

/-- info: 'WeaklyModularCurvature.Interaction.valid4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.valid4

/-- info: 'WeaklyModularCurvature.Interaction.attained4' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.attained4

/-- info: 'WeaklyModularCurvature.Interaction.free5_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_rows

/-- info: 'WeaklyModularCurvature.Interaction.free5_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.free5_bound

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_rows' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_rows

/-- info: 'WeaklyModularCurvature.Interaction.restricted5_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.restricted5_bound

/-- info: 'WeaklyModularCurvature.Interaction.group5_0' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_0

/-- info: 'WeaklyModularCurvature.Interaction.group5_1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_1

/-- info: 'WeaklyModularCurvature.Interaction.group5_2' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.group5_2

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

/-- info: 'WeaklyModularCurvature.Interaction.valid5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.valid5

/-- info: 'WeaklyModularCurvature.Interaction.attained5' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.attained5

/-- info: 'WeaklyModularCurvature.Triples.digits' depends on axioms: [propext] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.digits

/-- info: 'WeaklyModularCurvature.Triples.decode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.decode

/-- info: 'WeaklyModularCurvature.Triples.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.nested

/-- info: 'WeaklyModularCurvature.Triples.space' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.space

/-- info: 'WeaklyModularCurvature.Triples.gain_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.gain_number

/-- info: 'WeaklyModularCurvature.Triples.sum_number' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.sum_number

/-- info: 'WeaklyModularCurvature.Interaction.spend_of_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.spend_of_run

/-- info: 'WeaklyModularCurvature.Triples.transfer' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.transfer

/-- info: 'WeaklyModularCurvature.Triples.uniform_witness' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.uniform_witness

/-- info: 'WeaklyModularCurvature.Triples.uniform_minimum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.uniform_minimum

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

/-- info: 'WeaklyModularCurvature.Triples.capG' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.capG

/-- info: 'WeaklyModularCurvature.Triples.effective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.effective

/-- info: 'WeaklyModularCurvature.Triples.geom_phi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geom_phi

/-- info: 'WeaklyModularCurvature.Triples.geometric_lower' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.geometric_lower

/-- info: 'WeaklyModularCurvature.Triples.attain_samples' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Triples.attain_samples

/-- info: 'WeaklyModularCurvature.Interaction.goal_card' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.goal_card

/-- info: 'WeaklyModularCurvature.Interaction.coloring' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.coloring

/-- info: 'WeaklyModularCurvature.Interaction.position' depends on axioms: [propext, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.position

/-- info: 'WeaklyModularCurvature.Interaction.prior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.prior

/-- info: 'WeaklyModularCurvature.Interaction.at_round' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.at_round

/-- info: 'WeaklyModularCurvature.Interaction.goal_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.goal_index

/-- info: 'WeaklyModularCurvature.Interaction.prefix_path' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.prefix_path

/-- info: 'WeaklyModularCurvature.Interaction.realize' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.realize

/-- info: 'WeaklyModularCurvature.Interaction.witness4_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.witness4_run

/-- info: 'WeaklyModularCurvature.Interaction.witness5_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Interaction.witness5_run

/-- info: 'WeaklyModularCurvature.Blocks.marginal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.marginal

/-- info: 'WeaklyModularCurvature.Blocks.dr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.dr

/-- info: 'WeaklyModularCurvature.Blocks.total' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.total

/-- info: 'WeaklyModularCurvature.Blocks.normalized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.normalized

/-- info: 'WeaklyModularCurvature.Blocks.eta' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.eta

/-- info: 'WeaklyModularCurvature.Blocks.sharp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.sharp

/-- info: 'WeaklyModularCurvature.Blocks.joint_sandwich' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.joint_sandwich

/-- info: 'WeaklyModularCurvature.Blocks.limits' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.limits

/-- info: 'WeaklyModularCurvature.Blocks.comparisons' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Blocks.comparisons

/-- info: 'WeaklyModularCurvature.Oracle.base_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.base_ok

/-- info: 'WeaklyModularCurvature.Oracle.bump_ok' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.bump_ok

/-- info: 'WeaklyModularCurvature.Oracle.base_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.base_gain

/-- info: 'WeaklyModularCurvature.Oracle.spike_gain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.spike_gain

/-- info: 'WeaklyModularCurvature.Oracle.base_score' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.base_score

/-- info: 'WeaklyModularCurvature.Oracle.hidden_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.hidden_bounds

/-- info: 'WeaklyModularCurvature.Oracle.separated' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.separated

/-- info: 'WeaklyModularCurvature.Oracle.hit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.hit

/-- info: 'WeaklyModularCurvature.Oracle.deterministic' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.deterministic

/-- info: 'WeaklyModularCurvature.Oracle.randomized' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.randomized

/-- info: 'WeaklyModularCurvature.Oracle.passes_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.passes_base

/-- info: 'WeaklyModularCurvature.Oracle.fails_bump' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.fails_bump

/-- info: 'WeaklyModularCurvature.Oracle.same_run' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.same_run

/-- info: 'WeaklyModularCurvature.Oracle.run_cost' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Oracle.run_cost

/-- info: 'WeaklyModularCurvature.Ratio.weight_union' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.weight_union

/-- info: 'WeaklyModularCurvature.Ratio.subproblem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.subproblem

/-- info: 'WeaklyModularCurvature.Ratio.weight_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.weight_pos

/-- info: 'WeaklyModularCurvature.Ratio.nested' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.nested

/-- info: 'WeaklyModularCurvature.Ratio.solve' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.solve

/-- info: 'WeaklyModularCurvature.Ratio.compute' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.compute

/-- info: 'WeaklyModularCurvature.Ratio.cut' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.cut

/-- info: 'WeaklyModularCurvature.Ratio.curvature' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.curvature

/-- info: 'WeaklyModularCurvature.Ratio.recorded' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.recorded

/-- info: 'WeaklyModularCurvature.Ratio.common' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Ratio.common

/-- info: 'WeaklyModularCurvature.Spectral.reverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Spectral.reverse

/-- info: 'WeaklyModularCurvature.Spectral.trace_positive' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Spectral.trace_positive

/-- info: 'WeaklyModularCurvature.Spectral.ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Spectral.ratio

/-- info: 'WeaklyModularCurvature.Spectral.restrict_upper' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs in
#print axioms WeaklyModularCurvature.Spectral.restrict_upper
