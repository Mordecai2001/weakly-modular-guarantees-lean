import WeaklyModularCurvature.TwoBounds
import WeaklyModularCurvature.Classes

/-!
# One supermodularity ratio

The paper states Theorems 1 and 2 and Corollary 3 with one supermodularity ratio `η`, the
ratio of Bogunovic et al.: `η Σ_{j ∈ T} ρ_j(S) ≤ ρ_T(S)` for all disjoint `S` and `T`. It gives
the inequality for the batches and the inequality at the empty set
(`supermod_global_restrict`), so each result below is the two-ratio result of `SetFunction`,
`Corollaries` and `TwoBounds` with both ratios equal to `η`. For runs, one constant `η`
satisfies the run inequalities (b) and (e).
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- The supermodularity ratio of Bogunovic et al., for all disjoint sets `S` and `T`. -/
def SupermodRatioAll (F : Finset V → ℝ) (η : ℝ) : Prop :=
  ∀ S T, Disjoint S T → η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S

/-- **Theorem 1 with one ratio `η`.** -/
theorem theorem1_one_eta (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    phi α (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem1 F Q O q l γ η α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat
    (supermod_global_restrict hηall q).1 hcurv hQcard hQdisj hgreedy hO

/-- **Theorem 1 with one ratio `η`**, exponential form. -/
theorem theorem1_one_eta_exp (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 < α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    (1 - Real.exp (-(α * (γ * η)))) / α * F O ≤ F (runA Q l) :=
  theorem1_exp F Q O q l γ η α hq hl hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat
    (supermod_global_restrict hηall q).1 hcurv hQcard hQdisj hgreedy hO

/-- **Theorem 2 with one constant `η`** in the run inequalities (b) and (e). -/
theorem theorem2_one_eta_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l η) (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * phi (1 - η * (1 - β)) (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem2_run F Q O q l γ η η β hq hγ hγ1 hη hη1 hη hη1 hβ0 hβ1 hF0 hmono hγrat hηrat
    hηempty hinv hQcard hQdisj hgreedy hO

/-- **Theorem 2 with one constant `η`** in the run inequalities, exponential form. -/
theorem theorem2_one_eta_run_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l η) (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * Phi (1 - η * (1 - β)) (γ * η) * F O ≤ F (runA Q l) :=
  theorem2_run_Phi F Q O q l γ η η β hq hl hγ hγ1 hη hη1 hη hη1 hβ0 hβ1 hF0 hmono hγrat hηrat
    hηempty hinv hQcard hQdisj hgreedy hO

/-- **Theorem 2 with one ratio `η`.** -/
theorem theorem2_one_eta (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * phi (1 - η * (1 - β)) (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem2 F Q O q l γ η η β hq hγ hγ1 hη hη1 hη hη1 hβ0 hβ1 hF0 hmono hγrat
    (supermod_global_restrict hηall q).1 (supermod_global_restrict hηall q).2 hinv hQcard hQdisj
    hgreedy hO

/-- **Theorem 2 with one ratio `η`**, exponential form. -/
theorem theorem2_one_eta_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * η * Phi (1 - η * (1 - β)) (γ * η) * F O ≤ F (runA Q l) :=
  theorem2_Phi F Q O q l γ η η β hq hl hγ hγ1 hη hη1 hη hη1 hβ0 hβ1 hF0 hmono hγrat
    (supermod_global_restrict hηall q).1 (supermod_global_restrict hηall q).2 hinv hQcard hQdisj
    hgreedy hO

/-- **Corollary 3 with one constant `η`** in the run inequalities. -/
theorem four_parameter_one_eta_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l η) (hcurv : RunCurvature F Q (q * l) l α)
    (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (phi α (γ * η / l) l) (γ * η * phi (1 - η * (1 - β)) (γ * η / l) l) * F O
      ≤ F (runA Q l) :=
  four_parameter_run F Q O q l γ η η α β hq hγ hγ1 hη hη1 hη hη1 hα0 hα1 hβ0 hβ1 hF0 hmono
    hγrat hηrat hηempty hcurv hinv hQcard hQdisj hgreedy hO

/-- **Corollary 3 with one constant `η`** in the run inequalities, exponential form. -/
theorem four_parameter_one_eta_run_exp (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η α β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l η) (hcurv : RunCurvature F Q (q * l) l α)
    (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (Phi α (γ * η)) (γ * η * Phi (1 - η * (1 - β)) (γ * η)) * F O ≤ F (runA Q l) :=
  four_parameter_run_exp F Q O q l γ η η α β hq hl hγ hγ1 hη hη1 hη hη1 hα0 hα1 hβ0 hβ1 hF0
    hmono hγrat hηrat hηempty hcurv hinv hQcard hQdisj hgreedy hO

/-- **Corollary 3 with one ratio `η`.** -/
theorem four_parameter_one_eta (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (phi α (γ * η / l) l) (γ * η * phi (1 - η * (1 - β)) (γ * η / l) l) * F O
      ≤ F (runA Q l) :=
  four_parameter F Q O q l γ η η α β hq hγ hγ1 hη hη1 hη hη1 hα0 hα1 hβ0 hβ1 hF0 hmono hγrat
    (supermod_global_restrict hηall q).1 (supermod_global_restrict hηall q).2 hcurv hinv hQcard
    hQdisj hgreedy hO

/-- **Corollary 3 with one ratio `η`**, exponential form. -/
theorem four_parameter_one_eta_exp (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η α β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (Phi α (γ * η)) (γ * η * Phi (1 - η * (1 - β)) (γ * η)) * F O ≤ F (runA Q l) :=
  four_parameter_exp F Q O q l γ η η α β hq hl hγ hγ1 hη hη1 hη hη1 hα0 hα1 hβ0 hβ1 hF0 hmono
    hγrat (supermod_global_restrict hηall q).1 (supermod_global_restrict hηall q).2 hcurv hinv
    hQcard hQdisj hgreedy hO

end WeaklyModularCurvature
