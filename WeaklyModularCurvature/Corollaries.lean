import WeaklyModularCurvature.Theorem2

/-! # Lower bound on the submodularity ratio from inverse curvature. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- **`γ ≥ 1 - β` (Section 2.2).** Definition 4 gives the ratio of Definition 1 with
`γ = 1 - β`, for sets of every size. -/
lemma gamma_of_beta (F : Finset V → ℝ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (S T : Finset V) (hST : Disjoint S T) :
    (1 - β) * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j :=
  set_inv_curv_gen F β hinv T S (fun _ => S) hST.symm (fun _ _ => le_rfl)

end WeaklyModularCurvature
