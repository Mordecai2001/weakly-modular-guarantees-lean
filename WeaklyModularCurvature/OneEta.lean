import WeaklyModularCurvature.TwoBounds
import WeaklyModularCurvature.Classes

/-! # Global supermodularity ratio used by the credit theorems. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- The supermodularity ratio of Bogunovic et al., for all disjoint sets `S` and `T`. -/
def SupermodRatioAll (F : Finset V → ℝ) (η : ℝ) : Prop :=
  ∀ S T, Disjoint S T → η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S

end WeaklyModularCurvature
