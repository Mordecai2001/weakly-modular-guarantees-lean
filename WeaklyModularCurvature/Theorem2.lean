import WeaklyModularCurvature.SetFunction

/-! # Inverse-curvature comparison for a set of items. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- Definition 4 item by item: `(1-β)(F(S ∪ T) - F(S)) ≤ Σ_{j ∈ T} ρ_j(R_j)` for `T` disjoint from
`S` and bases `R_j ⊆ S`. -/
lemma set_inv_curv_gen (F : Finset V → ℝ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j) :
    ∀ (T S : Finset V) (R : V → Finset V), Disjoint T S → (∀ j ∈ T, R j ⊆ S) →
      (1 - β) * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F (R j) j := by
  intro T
  induction T using Finset.induction_on with
  | empty => intro S R _ _; simp
  | insert t T ht ih =>
    intro S R hdisj hR
    have hdT : Disjoint T S := Finset.disjoint_of_subset_left (Finset.subset_insert _ _) hdisj
    have htS : t ∉ S := Finset.disjoint_left.mp hdisj (Finset.mem_insert_self _ _)
    have ih' := ih S R hdT (fun j hj => hR j (Finset.mem_insert_of_mem hj))
    have hc := hinv (R t) (S ∪ T) t
      ((hR t (Finset.mem_insert_self _ _)).trans Finset.subset_union_left)
      (by simp [htS, ht])
    unfold gain at hc
    rw [Finset.union_insert, Finset.sum_insert ht]
    unfold gain
    unfold gain at ih'
    have key : (1 - β) * (F (insert t (S ∪ T)) - F S)
        = (1 - β) * (F (insert t (S ∪ T)) - F (S ∪ T)) + (1 - β) * (F (S ∪ T) - F S) := by ring
    linarith

end WeaklyModularCurvature
