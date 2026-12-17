import WeaklyModularCurvature.Joint

/-! # Parameter floors and optimality of the comparison set. -/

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
