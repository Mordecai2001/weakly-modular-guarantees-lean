import WeaklyModularCurvature.Corollaries

/-! # Global ratio and curvature conditions used by the sharpness constructions. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- The submodularity ratio `γ` for sets of at most `k` items (Definition 1), the set form. -/
def SubmodRatio (F : Finset V → ℝ) (γ : ℝ) (k : ℕ) : Prop :=
  ∀ S T, Disjoint S T → T.card ≤ k → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j

/-- The supermodularity ratio `η` for sets of at most `q` items (Definition 2). -/
def SupermodRatio (F : Finset V → ℝ) (η : ℝ) (q : ℕ) : Prop :=
  ∀ S T, Disjoint S T → T.card ≤ q → η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S

/-- **`a`-weakly DR-submodular** (El Halabi and Jegelka, Def. 1). -/
def WeaklyDRSubmodular (F : Finset V → ℝ) (a : ℝ) : Prop :=
  ∀ S U j, S ⊆ U → j ∉ U → a * gain F U j ≤ gain F S j

/-- **`b`-weakly DR-supermodular** (El Halabi and Jegelka, Def. 1). -/
def WeaklyDRSupermodular (F : Finset V → ℝ) (b : ℝ) : Prop :=
  ∀ S U j, S ⊆ U → j ∉ U → b * gain F S j ≤ gain F U j

/-- `a`-weak DR-submodularity gives the submodularity ratio `a`, for sets of every size. -/
theorem submodRatio_of_DR (F : Finset V → ℝ) (a : ℝ) (h : WeaklyDRSubmodular F a)
    (k : ℕ) : SubmodRatio F a k := by
  intro S T hST _
  have hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - (1 - a)) * gain F U j ≤ gain F S j := by
    intro S U j h1 h2; rw [sub_sub_cancel]; exact h S U j h1 h2
  have := gamma_of_beta F (1 - a) hinv S T hST
  rwa [sub_sub_cancel] at this

/-- `b`-weak DR-supermodularity gives the supermodularity ratio `b`, for sets of every
size. -/
theorem supermodRatio_of_DR (F : Finset V → ℝ) (b : ℝ) (h : WeaklyDRSupermodular F b)
    (q : ℕ) : SupermodRatio F b q := by
  have key : ∀ (T S : Finset V), Disjoint S T →
      b * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S := by
    intro T
    induction T using Finset.induction_on with
    | empty => intro S _; simp
    | insert t T ht ih =>
      intro S hST
      have htS : t ∉ S := Finset.disjoint_right.mp hST (Finset.mem_insert_self _ _)
      have hST' : Disjoint S T :=
        Finset.disjoint_of_subset_right (Finset.subset_insert _ _) hST
      have h1 := h S (S ∪ T) t Finset.subset_union_left (by simp [htS, ht])
      have h2 := ih S hST'
      rw [Finset.sum_insert ht, Finset.union_insert]
      unfold gain at h1 ⊢
      unfold gain at h2
      nlinarith
  intro S T hST _
  exact key T S hST

/-- Section 2: `F` is normalized and monotone. -/
def NormalizedMonotone (F : Finset V → ℝ) : Prop :=
  F ∅ = 0 ∧ ∀ S T, S ⊆ T → F S ≤ F T

end WeaklyModularCurvature
