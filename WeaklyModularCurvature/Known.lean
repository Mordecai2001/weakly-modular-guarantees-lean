import WeaklyModularCurvature.Steps
import WeaklyModularCurvature.Classes

/-!
# The known results [K1] to [K6] and the three-item function

Each known result of Section 3 of the paper is proved here from the definitions, as a special
case of Theorem 1 or of its exponential form.

* `known_nwf` is K1, `known_cc` is K2, `known_dk` is K3, `known_bian` is K4,
  `known_bogunovic` is K5, and `known_sakaue` with `known_sakaue_submodular` is K6.
* `trapF`, `trap_greedy`, `trap_batch` and `trap_parameters` are the three-item function:
  `η = 1` and `α = 0` give no guarantee, and the function has `γ = 0` and `β = 1`.

Greedy is batch greedy with batches of one item, so its runs have `(Q i).card = 1`.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- A submodular function (per-item form) has submodularity ratio `1` for sets of every size. -/
lemma submodRatio_one_of_submodular (F : Finset V → ℝ)
    (hsub : ∀ S U j, S ⊆ U → j ∉ U → gain F U j ≤ gain F S j) (k : ℕ) :
    SubmodRatio F 1 k :=
  submodRatio_of_DR F 1 (fun S U j h1 h2 => by rw [one_mul]; exact hsub S U j h1 h2) k

/-- **K1 (Nemhauser, Wolsey and Fisher).** Greedy on a monotone submodular function attains
`[1 - (1 - 1/k)^k] F(O) ≥ (1 - e^{-1}) F(O)`. -/
theorem known_nwf (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k : ℕ) (hk : 0 < k)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hsub : ∀ S U j, S ⊆ U → j ∉ U → gain F U j ≤ gain F S j)
    (hQcard : ∀ i < k, (Q i).card = 1) (hQdisj : ∀ i < k, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < k, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = 1 * k) :
    (1 - (1 - 1 / (k : ℝ)) ^ k) * F O ≤ F (runA Q k) ∧
      (1 - Real.exp (-1)) * F O ≤ F (runA Q k) := by
  have h := recover_jmm F Q O 1 k 1 1 one_pos one_pos le_rfl zero_le_one le_rfl hF0 hmono
    (submodRatio_one_of_submodular F hsub (1 * k)) (eta_one_of_q1 F) hQcard hQdisj hgreedy hO
  rw [mul_one] at h
  refine ⟨h, ?_⟩
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hb := Real.one_sub_div_pow_le_exp_neg (show (1 : ℝ) ≤ k by exact_mod_cast hk)
  have := mul_le_mul_of_nonneg_right
    (show 1 - Real.exp (-1) ≤ 1 - (1 - 1 / (k : ℝ)) ^ k by linarith) hFO
  linarith

/-- **K2 (Conforti and Cornuéjols).** Greedy on a monotone submodular function with total
curvature `α` attains `(1/α)[1 - (1 - α/k)^k] F(O) ≥ (1/α)(1 - e^{-α}) F(O)`, read as their
limit `F(O)` for `α = 0`. The total curvature is given by `(1-α) ρ_j(∅) ≤ ρ_j(V \ {j})`. -/
theorem known_cc [Fintype V] (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k : ℕ)
    (α : ℝ) (hk : 0 < k) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hsub : ∀ S U j, S ⊆ U → j ∉ U → gain F U j ≤ gain F S j)
    (htot : ∀ j, (1 - α) * gain F ∅ j ≤ gain F (Finset.univ.erase j) j)
    (hQcard : ∀ i < k, (Q i).card = 1) (hQdisj : ∀ i < k, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < k, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = 1 * k) :
    phi α (1 / k) k * F O ≤ F (runA Q k) ∧ Phi α 1 * F O ≤ F (runA Q k) := by
  have hcurv := total_curvature_dr F α hα1 hsub htot
  have hγ := submodRatio_one_of_submodular F hsub (1 * k)
  refine ⟨recover_bian F Q O k 1 α one_pos le_rfl hα0 hα1 hF0 hmono hγ hcurv hQcard hQdisj
    hgreedy hO, ?_⟩
  have h := theorem1_Phi F Q O 1 k 1 1 α one_pos hk one_pos le_rfl zero_le_one le_rfl hα0 hα1
    hF0 hmono hγ (eta_one_of_q1 F) hcurv hQcard hQdisj hgreedy hO
  rwa [mul_one] at h

/-- **K3 (Das and Kempe).** Under Definition 1, greedy attains
`[1 - (1 - γ/k)^k] F(O) ≥ (1 - e^{-γ}) F(O)`. -/
theorem known_dk (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k : ℕ)
    (γ : ℝ) (hk : 0 < k) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ 1 * k →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hQcard : ∀ i < k, (Q i).card = 1) (hQdisj : ∀ i < k, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < k, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = 1 * k) :
    (1 - (1 - γ / k) ^ k) * F O ≤ F (runA Q k) ∧
      (1 - Real.exp (-γ)) * F O ≤ F (runA Q k) := by
  have h := recover_jmm F Q O 1 k γ 1 one_pos hγ hγ1 zero_le_one le_rfl hF0 hmono hγrat
    (eta_one_of_q1 F) hQcard hQdisj hgreedy hO
  rw [mul_one] at h
  refine ⟨h, ?_⟩
  have hcurv1 : ∀ S U j, S ⊆ U → j ∉ U → (1 - 1) * gain F S j ≤ gain F U j := by
    intro S U j _ _; rw [sub_self, zero_mul]; exact gain_nonneg F hmono U j
  have h2 := theorem1_exp F Q O 1 k γ 1 1 one_pos hk hγ hγ1 zero_le_one le_rfl one_pos le_rfl
    hF0 hmono hγrat (eta_one_of_q1 F) hcurv1 hQcard hQdisj hgreedy hO
  simpa using h2

/-- **K4 (Bian et al.).** Under Definitions 1 and 3, greedy attains
`(1/α)[1 - (1 - αγ/k)^k] F(O) ≥ (1/α)(1 - e^{-αγ}) F(O)`, read as their limit `γ F(O)` for
`α = 0`. -/
theorem known_bian (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k : ℕ)
    (γ α : ℝ) (hk : 0 < k) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ 1 * k →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < k, (Q i).card = 1) (hQdisj : ∀ i < k, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < k, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = 1 * k) :
    phi α (γ / k) k * F O ≤ F (runA Q k) ∧ Phi α γ * F O ≤ F (runA Q k) := by
  refine ⟨recover_bian F Q O k γ α hγ hγ1 hα0 hα1 hF0 hmono hγrat hcurv hQcard hQdisj hgreedy
    hO, ?_⟩
  have h := theorem1_Phi F Q O 1 k γ 1 α one_pos hk hγ hγ1 zero_le_one le_rfl hα0 hα1 hF0 hmono
    hγrat (eta_one_of_q1 F) hcurv hQcard hQdisj hgreedy hO
  rwa [mul_one] at h

/-- **K5 (Bogunovic et al. with Das and Kempe).** Under Definition 4 with `β < 1`, greedy attains
`(1 - e^{-(1-β)}) F(O)`, because `γ ≥ 1 - β` (Section 2.2) gives Definition 1 with `γ = 1 - β`. -/
theorem known_bogunovic (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k : ℕ)
    (β : ℝ) (hk : 0 < k) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < k, (Q i).card = 1) (hQdisj : ∀ i < k, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < k, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = 1 * k) :
    (1 - Real.exp (-(1 - β))) * F O ≤ F (runA Q k) :=
  (known_dk F Q O k (1 - β) hk (by linarith) (by linarith) hF0 hmono
    (fun S T hST _ => gamma_of_beta F β hinv S T hST) hQcard hQdisj hgreedy hO).2

/-- **K6 (Sakaue; Jagalur-Mohan and Marzouk).** Under Definitions 1 and 2, batch greedy attains
`[1 - (1 - qγη_q/k)^l] F(O) ≥ (1 - e^{-γη_q}) F(O)`, written with `k = q l`. -/
theorem known_sakaue (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    (1 - (1 - γ * η / l) ^ l) * F O ≤ F (runA Q l) ∧
      (1 - Real.exp (-(γ * η))) * F O ≤ F (runA Q l) := by
  refine ⟨recover_jmm F Q O q l γ η hq hγ hγ1 hη hη1 hF0 hmono hγrat hηrat hQcard hQdisj
    hgreedy hO, ?_⟩
  have hcurv1 : ∀ S U j, S ⊆ U → j ∉ U → (1 - 1) * gain F S j ≤ gain F U j := by
    intro S U j _ _; rw [sub_self, zero_mul]; exact gain_nonneg F hmono U j
  have h := theorem1_exp F Q O q l γ η 1 hq hl hγ hγ1 hη hη1 one_pos le_rfl hF0 hmono hγrat
    hηrat hcurv1 hQcard hQdisj hgreedy hO
  simpa using h

/-- **K6, submodular case.** With `γ = 1`, batch greedy attains `(1 - e^{-η_q}) F(O)`. -/
theorem known_sakaue_submodular (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (η : ℝ) (hq : 0 < q) (hl : 0 < l) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hsub : ∀ S T, Disjoint S T → T.card ≤ q * l →
      1 * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    (1 - Real.exp (-η)) * F O ≤ F (runA Q l) := by
  have h := (known_sakaue F Q O q l 1 η hq hl one_pos le_rfl hη hη1 hF0 hmono hsub hηrat
    hQcard hQdisj hgreedy hO).2
  simpa using h

/-! ### The three-item function: no guarantee from `η` and `α` alone -/

/-- The indicator of `{0, 1} ⊆ S` plus `ε` times the indicator of `2 ∈ S`, on three items. -/
noncomputable def trapF (ε : ℝ) (S : Finset (Fin 3)) : ℝ :=
  (if ({0, 1} : Finset (Fin 3)) ⊆ S then 1 else 0) + (if (2 : Fin 3) ∈ S then ε else 0)

lemma trapF_gain (ε : ℝ) (S : Finset (Fin 3)) (j : Fin 3) (hj : j ∉ S) :
    gain (trapF ε) S j =
      ((if ({0, 1} : Finset (Fin 3)) ⊆ insert j S then 1 else 0)
        - (if ({0, 1} : Finset (Fin 3)) ⊆ S then 1 else 0))
      + (if j = 2 then ε else 0) := by
  unfold gain trapF
  by_cases h2 : j = 2
  · subst h2
    have : (2 : Fin 3) ∉ S := hj
    simp [this]
    ring
  · have : (2 : Fin 3) ∈ insert j S ↔ (2 : Fin 3) ∈ S := by
      rw [Finset.mem_insert]; constructor
      · rintro (h | h)
        · exact absurd h.symm h2
        · exact h
      · exact Or.inr
    simp only [this, h2, ↓reduceIte]
    ring

/-- `trapF` is DR-supermodular, that is, Definition 3 holds with `α = 0`. -/
lemma trapF_alpha_zero (ε : ℝ) :
    ∀ S U j, S ⊆ U → j ∉ U → (1 - 0) * gain (trapF ε) S j ≤ gain (trapF ε) U j := by
  intro S U j hSU hjU
  have hjS : j ∉ S := fun h => hjU (hSU h)
  rw [sub_zero, one_mul, trapF_gain ε S j hjS, trapF_gain ε U j hjU]
  have key : (if ({0, 1} : Finset (Fin 3)) ⊆ insert j S then (1 : ℝ) else 0)
      - (if ({0, 1} : Finset (Fin 3)) ⊆ S then 1 else 0)
      ≤ (if ({0, 1} : Finset (Fin 3)) ⊆ insert j U then 1 else 0)
      - (if ({0, 1} : Finset (Fin 3)) ⊆ U then 1 else 0) := by
    by_cases hS : ({0, 1} : Finset (Fin 3)) ⊆ insert j S
    · by_cases hS' : ({0, 1} : Finset (Fin 3)) ⊆ S
      · -- the gain at `S` is `0`, and the gain at `U` is at least `0`
        have hU' : ({0, 1} : Finset (Fin 3)) ⊆ U := hS'.trans hSU
        have hU : ({0, 1} : Finset (Fin 3)) ⊆ insert j U := hU'.trans (Finset.subset_insert _ _)
        simp [hS, hS', hU, hU']
      · -- the gain at `S` is `1`, so `j ∈ {0, 1}`, and the gain at `U` is `1` too
        have hjP : j ∈ ({0, 1} : Finset (Fin 3)) := by
          by_contra hjP
          apply hS'
          intro x hx
          rcases Finset.mem_insert.1 (hS hx) with h | h
          · exact absurd (h ▸ hx) hjP
          · exact h
        have hU : ({0, 1} : Finset (Fin 3)) ⊆ insert j U :=
          hS.trans (Finset.insert_subset_insert j hSU)
        have hU' : ¬ ({0, 1} : Finset (Fin 3)) ⊆ U := fun h => hjU (h hjP)
        simp [hS, hS', hU, hU']
    · -- the gain at `S` is `-[{0,1} ⊆ S] ≤ 0`, and the gain at `U` is at least `0`
      have hS' : ¬ ({0, 1} : Finset (Fin 3)) ⊆ S := fun h => hS (h.trans (Finset.subset_insert _ _))
      by_cases hU : ({0, 1} : Finset (Fin 3)) ⊆ insert j U
      · by_cases hU' : ({0, 1} : Finset (Fin 3)) ⊆ U <;> simp [hS, hS', hU, hU']
      · have hU' : ¬ ({0, 1} : Finset (Fin 3)) ⊆ U :=
          fun h => hU (h.trans (Finset.subset_insert _ _))
        simp [hS, hS', hU, hU']
  linarith

lemma trapF_mono (ε : ℝ) (hε : 0 ≤ ε) : ∀ S T, S ⊆ T → trapF ε S ≤ trapF ε T := by
  intro S T h
  unfold trapF
  have h1 : (if ({0, 1} : Finset (Fin 3)) ⊆ S then (1 : ℝ) else 0)
      ≤ if ({0, 1} : Finset (Fin 3)) ⊆ T then 1 else 0 := by
    by_cases hS : ({0, 1} : Finset (Fin 3)) ⊆ S
    · simp [hS, hS.trans h]
    · by_cases hT : ({0, 1} : Finset (Fin 3)) ⊆ T <;> simp [hS, hT]
  have h2 : (if (2 : Fin 3) ∈ S then ε else 0) ≤ if (2 : Fin 3) ∈ T then ε else 0 := by
    by_cases hS : (2 : Fin 3) ∈ S
    · simp [hS, h hS]
    · by_cases hT : (2 : Fin 3) ∈ T <;> simp [hS, hT, hε]
  linarith

/-- **No guarantee from `η` and `α` alone (greedy).** For every `c > 0` there is a normalized
monotone function with `α = 0` and `η = 1` for batches of every size, and a run of greedy with
two rounds, on which greedy attains less than `c` times the value of a set of two items. -/
theorem trap_greedy (c : ℝ) (hc : 0 < c) :
    ∃ (F : Finset (Fin 3) → ℝ) (Q : ℕ → Finset (Fin 3)) (O : Finset (Fin 3)),
      F ∅ = 0 ∧ (∀ S T, S ⊆ T → F S ≤ F T) ∧
      (∀ S U j, S ⊆ U → j ∉ U → (1 - 0) * gain F S j ≤ gain F U j) ∧
      (∀ q, SupermodRatio F 1 q) ∧
      (∀ i < 2, (Q i).card = 1) ∧ (∀ i < 2, Disjoint (Q i) (runA Q i)) ∧
      (∀ i < 2, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) ∧
      O.card = 2 ∧ F (runA Q 2) < c * F O := by
  set ε := c / 2 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨trapF ε, fun i => if i = 0 then {2} else {0}, {0, 1}, ?_, trapF_mono ε hε0.le,
    trapF_alpha_zero ε, ?_, ?_, ?_, ?_, by decide, ?_⟩
  · simp [trapF]
  · intro q
    have h := supermodRatio_of_DR (trapF ε) 1 (by
      intro S U j hSU hjU
      have := trapF_alpha_zero ε S U j hSU hjU
      rwa [sub_zero] at this) q
    exact h
  · intro i hi
    interval_cases i <;> simp
  · intro i hi
    interval_cases i <;> simp [runA]
  · intro i hi a ha b hb hbQ
    interval_cases i
    · simp only [↓reduceIte] at ha hbQ
      rw [Finset.mem_singleton] at ha; subst ha
      simp only [runA] at hb ⊢
      have hb2 : b ≠ 2 := by simpa using hbQ
      rw [trapF_gain ε ∅ b (Finset.notMem_empty b), trapF_gain ε ∅ 2 (Finset.notMem_empty 2)]
      fin_cases b <;> simp_all [Finset.subset_iff] <;> linarith
    · simp only [one_ne_zero, ↓reduceIte] at ha hbQ
      rw [Finset.mem_singleton] at ha; subst ha
      simp only [runA, Finset.empty_union] at hb ⊢
      simp only [↓reduceIte] at hb ⊢
      have hb0 : b ≠ 0 := by simpa using hbQ
      have hb2 : b ∉ ({2} : Finset (Fin 3)) := hb
      rw [trapF_gain ε {2} b hb2, trapF_gain ε {2} 0 (by decide)]
      fin_cases b <;> simp_all [Finset.subset_iff]
  · have hA : runA (fun i => if i = 0 then ({2} : Finset (Fin 3)) else {0}) 2 = {2, 0} := by
      simp [runA]
    rw [hA]
    simp [trapF, Finset.subset_iff]
    linarith

/-- **No guarantee from `η` and `α` alone (batch greedy).** The same function, with one round
of two items. -/
theorem trap_batch (c : ℝ) (hc : 0 < c) :
    ∃ (F : Finset (Fin 3) → ℝ) (Q : ℕ → Finset (Fin 3)) (O : Finset (Fin 3)),
      F ∅ = 0 ∧ (∀ S T, S ⊆ T → F S ≤ F T) ∧
      (∀ S U j, S ⊆ U → j ∉ U → (1 - 0) * gain F S j ≤ gain F U j) ∧
      (∀ q, SupermodRatio F 1 q) ∧
      (∀ i < 1, (Q i).card = 2) ∧ (∀ i < 1, Disjoint (Q i) (runA Q i)) ∧
      (∀ i < 1, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) ∧
      O.card = 2 ∧ F (runA Q 1) < c * F O := by
  set ε := c / 2 with hε
  have hε0 : 0 < ε := by positivity
  refine ⟨trapF ε, fun _ => {2, 0}, {0, 1}, ?_, trapF_mono ε hε0.le, trapF_alpha_zero ε, ?_,
    ?_, ?_, ?_, by decide, ?_⟩
  · simp [trapF]
  · intro q
    exact supermodRatio_of_DR (trapF ε) 1 (by
      intro S U j hSU hjU
      have := trapF_alpha_zero ε S U j hSU hjU
      rwa [sub_zero] at this) q
  · intro i hi; interval_cases i; decide
  · intro i hi; interval_cases i; simp [runA]
  · intro i hi a ha b hb hbQ
    interval_cases i
    simp only [runA] at hb ⊢
    have hb1 : b = 1 := by fin_cases b <;> simp_all
    subst hb1
    rw [trapF_gain ε ∅ 1 (Finset.notMem_empty 1), trapF_gain ε ∅ a (Finset.notMem_empty a)]
    have hc2 : (0 : ℝ) ≤ c / 2 := by positivity
    fin_cases a <;> simp_all [Finset.subset_iff]
  · simp [runA, trapF, Finset.subset_iff]
    linarith

/-- **The three-item function, the parameters.** `trapF` satisfies Definition 3 with `α = 0`
and Definition 2 with `η = 1` for batches of every size. No `γ > 0` satisfies Definition 1,
and no `β < 1` satisfies Definition 4. -/
theorem trap_parameters (ε : ℝ) :
    (∀ S U j, S ⊆ U → j ∉ U → (1 - 0) * gain (trapF ε) S j ≤ gain (trapF ε) U j) ∧
    (∀ q, SupermodRatio (trapF ε) 1 q) ∧
    (∀ γ, SubmodRatio (trapF ε) γ 2 → γ ≤ 0) ∧
    (∀ β, (∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain (trapF ε) U j ≤ gain (trapF ε) S j) →
      1 ≤ β) := by
  refine ⟨trapF_alpha_zero ε, fun q => supermodRatio_of_DR (trapF ε) 1 (by
      intro S U j hSU hjU
      have := trapF_alpha_zero ε S U j hSU hjU
      rwa [sub_zero] at this) q, fun γ hγ => ?_, fun β hβ => ?_⟩
  all_goals
    have a1 : ({0, 1} : Finset (Fin 3)) ⊆ {0, 1} := subset_refl _
    have a2 : (2 : Fin 3) ∉ ({0, 1} : Finset (Fin 3)) := by decide
    have a3 : ¬ ({0, 1} : Finset (Fin 3)) ⊆ ∅ := by decide
    have a4 : (2 : Fin 3) ∉ (∅ : Finset (Fin 3)) := by decide
    have a5 : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {0} := by decide
    have a6 : (2 : Fin 3) ∉ ({0} : Finset (Fin 3)) := by decide
    have a7 : ¬ ({0, 1} : Finset (Fin 3)) ⊆ {1} := by decide
    have a8 : (2 : Fin 3) ∉ ({1} : Finset (Fin 3)) := by decide
  · have h := hγ ∅ {0, 1} (Finset.disjoint_empty_left _) (by decide)
    rw [Finset.empty_union, Finset.sum_pair (by decide : (0 : Fin 3) ≠ 1)] at h
    simp only [gain, trapF, Finset.insert_empty, a1, a2, a3, a4, a5, a6, a7, a8,
      ↓reduceIte] at h
    linarith
  · have h := hβ ∅ {1} 0 (Finset.empty_subset _) (by decide)
    simp only [gain, trapF, Finset.insert_empty, a1, a2, a3, a4, a5, a6, a7, a8,
      ↓reduceIte] at h
    linarith

end WeaklyModularCurvature
