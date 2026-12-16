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
