import WeaklyModularCurvature.Joint

/-! # Necessary parameter tests and certificates of sharpness -/
noncomputable section
open Finset
namespace WeaklyModularCurvature
variable {V : Type} [DecidableEq V]

/-- Average over all possible first items. This avoids division at beta = 1. -/
theorem inverse_floor (F : Finset V → ℝ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (S T : Finset V) (h : Disjoint S T) :
    (T.card:ℝ)*(1-β)*(F (S∪T)-F S) ≤ ((T.card:ℝ)-β)*∑ a ∈ T, gain F S a := by
  let p := ∑ a ∈ T, gain F S a
  have each : ∀ a ∈ T, (1-β)*(F (S∪T)-F S) + β*gain F S a ≤ p := by
    intro a ha
    have hd : Disjoint (T.erase a) (insert a S) := by
      apply disjoint_left.mpr
      intro b hb
      have h1 := mem_erase.mp hb
      simp [h1.1,disjoint_right.mp h h1.2]
    have hh := set_inv_curv_gen F β hinv (T.erase a) (insert a S) (fun _ => S)
      hd (fun _ _ => subset_insert _ _)
    have he : insert a S ∪ T.erase a = S ∪ T := by
      ext b
      simp only [mem_union,mem_insert,mem_erase]
      by_cases e : b = a
      · subst b; simp [ha]
      tauto
    rw [he] at hh
    have he' : ∑ j ∈ T.erase a, gain F S j + gain F S a = p :=
      sum_erase_add _ _ ha
    unfold gain at hh he' ⊢
    linarith
  have hs := sum_le_sum each
  rw [sum_add_distrib,sum_const,sum_const,nsmul_eq_mul,nsmul_eq_mul,← mul_sum] at hs
  unfold p at hs
  linarith

/-- Recover lower bounds on earlier singleton values from the ratio on pairs. -/
theorem pair_backward (F : Finset V → ℝ) (g : ℝ)
    (hr : ∀ S T, Disjoint S T → g*(F (S∪T)-F S) ≤ ∑ a ∈ T, gain F S a)
    (S : Finset V) (a b : V) (hn : a ≠ b) (ha : a ∉ S) (hb : b ∉ S) :
    g*gain F (insert b S) a - (1-g)*gain F S b ≤ gain F S a := by
  have h := hr S {a,b} (by simp [ha,hb])
  rw [sum_pair hn,show S ∪ {a,b} = insert a (insert b S) by ext j; simp] at h
  unfold gain at *
  linarith

/-- Dual certificate for the 63-variable three-round problem. Variables A,B,C
are count-table entries f(0,0,1), f(0,1,1) and f(6,2,2). -/
theorem interior_infeasible (A B C : ℝ)
    (pair0 : 19/20*B ≤ 19/120 + A)
    (pair1 : 19/20*(323/1200 + 6517/48000) + 21/20*(19/120) ≤ 323/1200 + B)
    (emptyBase : 17/20*(6*(19/120)+2*(19/120)+2*A) ≤ C)
    (eq : C = 74117/60000) : False := by
  linarith

/-- Auxiliary inequalities from adding the optimum or a single optimal
item to an exact prefix. All sums are in units F(O)=1. -/
theorem sharp_cuts (g r k y w D s : ℝ) (hg : 0 < g) (_hr : 0 < r)
    (hk : 0 < k) (hs : y-D ≤ r*s)
    (hO : r*(s+g) ≤ y+w)
    (ho : r*(s+g/k) ≤ y+w*g/k) :
    g*r-D ≤ w ∧ r-k*D/g ≤ w := by
  constructor
  · linarith
  · have e := mul_le_mul_of_nonneg_right ho hk.le
    field_simp at e ⊢
    linarith [mul_le_mul_of_nonneg_left hs hk.le]

/-- The following is the final step in completing a feasible prefix.
The candidate attains y and has value one at O. The lower bound against
every size-k comparison set forces optimality even after extension. -/
theorem completion_optimal (F : Finset V → ℝ) (A O : Finset V) (k : ℕ) (y : ℝ)
    (hy : 0 < y) (hO : F O = 1) (hA : F A = y)
    (bound : ∀ T : Finset V, T.card = k → y*F T ≤ F A)
    (mono : ∀ S T, S ⊆ T → F S ≤ F T) (hsize : O.card = k) :
    ∀ S : Finset V, S.card ≤ k → F S ≤ F O := by
  intro S hs
  obtain ⟨T,hst,_,hT⟩ := exists_subsuperset_card_eq (subset_union_left (s₁ := S) (s₂ := O))
    hs (hsize ▸ card_le_card (subset_union_right (s₁ := S) (s₂ := O)))
  apply (mono _ _ hst).trans
  apply le_of_mul_le_mul_left _ hy
  rw [hO,mul_one,← hA]
  simpa [hA] using bound T hT

end WeaklyModularCurvature
