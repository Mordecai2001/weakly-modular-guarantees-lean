import WeaklyModularCurvature.Orders
import WeaklyModularCurvature.Sharp
noncomputable section
namespace WeaklyModularCurvature.Interaction
open Finset Prefix Completion
variable {V : Type} [DecidableEq V] [Fintype V] {F : Finset V → ℝ}
  {Q : ℕ → Finset V} {O : Finset V}

theorem optimum4 (hv : Valid F (4/5) (17/20) (1/20) (1/2))
    (path : Path F Q 1 5) (size : O.card = 5) (norm : F O = 1) :
    value4 ≤ F (runA Q 5) ∧
    (F (runA Q 5) ≤ value4 → Disjoint (runA Q 4) O ∧
      ∃ H D, H = orbitMean F O ∧ Valid H (4/5) (17/20) (1/20) (1/2) ∧ Fibers 4 (bins O Q) D ∧
        flat 4 (bins O Q) H ∧ feasible 4 (fun t => H (point 4 D t)) ∧
        H (point 4 D 31) = value4 ∧ ¬ lowerOrder 4 (fun t => H (point 4 D t))) := by
  rcases le_or_gt (F (runA Q 5)) value4 with u|u
  · have dis := no_overlap4 hv path size norm u
    obtain ⟨H,D,formula,valid,classes,eq,hf,v⟩ := extract hv path dis size norm grid4 layout4
    obtain ⟨lo,no⟩ := separation4.2.2 _ hf
    have e : H (point 4 D 31) ≤ value4 := v.trans u
    exact ⟨lo.trans v,fun _ => ⟨dis,H,D,formula,valid,classes,eq,hf,le_antisymm e lo,no e⟩⟩
  exact ⟨u.le,fun h => (u.not_ge h).elim⟩

theorem minimum4 :
    ∃ G R, Valid G (4/5) (17/20) (1/20) (1/2) ∧ G (goal 4) = 1 ∧
      Path G R 1 5 ∧ G (runA R 5) = value4 ∧
      ∀ T : Finset (Label 4), T.card ≤ 5 → G T ≤ G (goal 4) := by
  obtain ⟨G,R,v,n,p,u⟩ := witness4_run
  have cost := le_antisymm u (optimum4 v p goal_card n).1
  refine ⟨G,R,v,n,p,cost,completion_optimal G _ _ 5 value4 (by unfold value4; positivity)
    n cost ?_ v.mono goal_card⟩
  intro T ht
  by_cases z : G T = 0
  · rw [z,mul_zero,cost]; unfold value4; positivity
  have gt : 0 < G T := lt_of_le_of_ne (by simpa [v.zero] using v.mono ∅ T (empty_subset _)) (Ne.symm z)
  let H := fun A => (G T)⁻¹*G A
  have valid : Valid H (4/5) (17/20) (1/20) (1/2) := by
    simpa [H] using weighted ({()} : Finset Unit) (fun _ => G) (fun _ => (G T)⁻¹)
      (fun _ _ => by positivity) (fun _ _ => v)
  have hp : Path H R 1 5 := by
    refine ⟨p.size,p.dis,?_⟩
    intro i hi a ha b hb out
    unfold gain H
    rw [← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left (p.greedy i hi a ha b hb out) (by positivity)
  have l := (optimum4 valid hp ht (by simp [H,z])).1
  unfold H at l
  rwa [← div_eq_inv_mul,le_div_iff₀ gt] at l

theorem optimum5 (hv : Valid F (4/5) (17/20) (1/20) (1/2))
    (path : Path F Q 1 6) (size : O.card = 6) (norm : F O = 1) :
    value5 ≤ F (runA Q 6) ∧
    (F (runA Q 6) ≤ value5 → Disjoint (runA Q 5) O ∧
      ∃ H D, H = orbitMean F O ∧ Valid H (4/5) (17/20) (1/20) (1/2) ∧ Fibers 5 (bins O Q) D ∧
        flat 5 (bins O Q) H ∧ feasible 5 (fun t => H (point 5 D t)) ∧
        H (point 5 D 63) = value5 ∧ ¬ lowerOrder 5 (fun t => H (point 5 D t))) := by
  rcases le_or_gt (F (runA Q 6)) value5 with u|u
  · have dis := no_overlap5 hv path size norm u
    obtain ⟨H,D,formula,valid,classes,eq,hf,v⟩ := extract hv path dis size norm grid5 layout5
    obtain ⟨lo,no⟩ := separation5.2.2 _ hf
    have e : H (point 5 D 63) ≤ value5 := v.trans u
    exact ⟨lo.trans v,fun _ => ⟨dis,H,D,formula,valid,classes,eq,hf,le_antisymm e lo,no e⟩⟩
  exact ⟨u.le,fun h => (u.not_ge h).elim⟩

theorem minimum5 :
    ∃ G R, Valid G (4/5) (17/20) (1/20) (1/2) ∧ G (goal 5) = 1 ∧
      Path G R 1 6 ∧ G (runA R 6) = value5 ∧
      ∀ T : Finset (Label 5), T.card ≤ 6 → G T ≤ G (goal 5) := by
  obtain ⟨G,R,v,n,p,u⟩ := witness5_run
  have cost := le_antisymm u (optimum5 v p goal_card n).1
  refine ⟨G,R,v,n,p,cost,completion_optimal G _ _ 6 value5 (by unfold value5; positivity)
    n cost ?_ v.mono goal_card⟩
  intro T ht
  by_cases z : G T = 0
  · rw [z,mul_zero,cost]; unfold value5; positivity
  have gt : 0 < G T := lt_of_le_of_ne (by simpa [v.zero] using v.mono ∅ T (empty_subset _)) (Ne.symm z)
  let H := fun A => (G T)⁻¹*G A
  have valid : Valid H (4/5) (17/20) (1/20) (1/2) := by
    simpa [H] using weighted ({()} : Finset Unit) (fun _ => G) (fun _ => (G T)⁻¹)
      (fun _ _ => by positivity) (fun _ _ => v)
  have hp : Path H R 1 6 := by
    refine ⟨p.size,p.dis,?_⟩
    intro i hi a ha b hb out
    unfold gain H
    rw [← mul_sub,← mul_sub]
    exact mul_le_mul_of_nonneg_left (p.greedy i hi a ha b hb out) (by positivity)
  have l := (optimum5 valid hp ht (by simp [H,z])).1
  unfold H at l
  rwa [← div_eq_inv_mul,le_div_iff₀ gt] at l
end WeaklyModularCurvature.Interaction
