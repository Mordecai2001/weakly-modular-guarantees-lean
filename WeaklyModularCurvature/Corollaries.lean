import WeaklyModularCurvature.Theorem2

/-!
# `γ ≥ 1 - β` (Section 2.2), `η_1 = 1`, the bounds of Bian et al. and of Sakaue, and Theorem 2

`gamma_of_beta` is `γ ≥ 1 - β` (Section 2.2) and `eta_one_of_q1` is the remark after
Definition 2 that every function has `η_1 = 1`. `recover_bian` and `recover_jmm` are the finite
bounds of K4 and K6 as special cases of Theorem 1, and `theorem2` is Lemma 6 for the second pair
(Theorem 2 for every run).
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-! ### `γ ≥ 1 - β` (Section 2.2) and `η_1 = 1` -/

/-- **`γ ≥ 1 - β` (Section 2.2).** Definition 4 gives the ratio of Definition 1 with
`γ = 1 - β`, for sets of every size. -/
lemma gamma_of_beta (F : Finset V → ℝ) (β : ℝ)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (S T : Finset V) (hST : Disjoint S T) :
    (1 - β) * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j :=
  set_inv_curv_gen F β hinv T S (fun _ => S) hST.symm (fun _ _ => le_rfl)

/-- **Definition 2, `η_1 = 1`.** For batches of one item, Definition 2 holds with `η = 1`. -/
lemma eta_one_of_q1 (F : Finset V → ℝ) (S T : Finset V) (_hST : Disjoint S T)
    (hT : T.card ≤ 1) : 1 * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hT with h0 | h1
  · rw [Finset.card_eq_zero] at h0; subst h0; simp
  · obtain ⟨a, rfl⟩ := Finset.card_eq_one.1 h1
    rw [Finset.sum_singleton, one_mul]
    unfold gain
    rw [show S ∪ {a} = insert a S by
      ext x; simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton]; tauto]

/-! ### Facts about `φ` -/

lemma phi_alpha_one (x : ℝ) (r : ℕ) : phi 1 x r = 1 - (1 - x) ^ r := by
  unfold phi; simp

/-! ### Recovered bounds -/

/-- **Recovered bound of Bian et al.** Greedy (`q = 1`) needs no `η`: Theorem 1 then gives
`(1/α)[1 - (1 - αγ/k)^k]` with the ratio `γ` of Definition 1. -/
theorem recover_bian (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (k : ℕ)
    (γ α : ℝ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ 1 * k →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < k, (Q i).card = 1) (hQdisj : ∀ i < k, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < k, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = 1 * k) :
    phi α (γ / k) k * F O ≤ F (runA Q k) := by
  have h := theorem1 F Q O 1 k γ 1 α one_pos hγ hγ1 zero_le_one le_rfl hα0 hα1 hF0 hmono
    hγrat (eta_one_of_q1 F) hcurv hQcard hQdisj hgreedy hO
  rwa [mul_one] at h

/-- **Recovered bound of Jagalur-Mohan and Marzouk.** For `α = 1`, Theorem 1 is the first
bound of K2,
`1 - (1 - qγη/k)^l` (written with `k = q l`). -/
theorem recover_jmm (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    (1 - (1 - γ * η / l) ^ l) * F O ≤ F (runA Q l) := by
  have hcurv1 : ∀ S U j, S ⊆ U → j ∉ U → (1 - 1) * gain F S j ≤ gain F U j := by
    intro S U j _ _; rw [sub_self, zero_mul]; exact gain_nonneg F hmono U j
  have h := theorem1 F Q O q l γ η 1 hq hγ hγ1 hη hη1 zero_le_one le_rfl hF0 hmono hγrat
    hηrat hcurv1 hQcard hQdisj hgreedy hO
  rwa [phi_alpha_one] at h

/-- **Theorem 2, along the run.** With `η` the ratio for batches and `ηs` the superadditivity
ratio, batch greedy secures `F(A_l) ≥ (γ ηs/c)[1 - (1 - cγη/l)^l] F(O)` with
`c = 1 - ηs(1-β)`, and `γ ηs γη F(O)` when `c = 0`, whenever the constants satisfy Definitions 1,
2 and 4 and the superadditivity ratio at the sets that the run visits (Definition 5). Here
`φ_l(c, x) = (1/c)[1 - (1 - c x)^l]`. -/
theorem theorem2_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l ηs) (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * ηs * phi (1 - ηs * (1 - β)) (γ * η / l) l * F O ≤ F (runA Q l) := by
  set κ := 1 - ηs * (1 - β) with hκ
  have hκ0 : 0 ≤ κ := by
    have : ηs * (1 - β) ≤ 1 := by nlinarith
    linarith
  have hκ1 : κ ≤ 1 := by
    have : 0 ≤ ηs * (1 - β) := mul_nonneg hηs (by linarith)
    linarith
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hQne : ∀ i < l, (Q i).Nonempty := fun i hi => by
    rw [← Finset.card_pos, hQcard i hi]; exact hq
  -- (b), (c), (d) do not use the curvature; take α = 1, which every monotone F satisfies
  have hcurv1 : RunCurvature F Q (q * l) l 1 := by
    intro _ _ t _ S U _ _ _ _ _; rw [sub_self, zero_mul]; exact gain_nonneg F hmono U t
  have L6 := fun i hi => round_ineqs_run F Q O q l γ η 1 hγ hγrat hηrat hcurv1 hQcard hQdisj
    hgreedy hO hF0 hq i hi
  have hscalar := theorem1_scalar κ γ η (q : ℝ) l
    (fun i => γ * ηs * F O - κ * Out F Q O i - In F Q O i) (fun i => (Kn Q O i : ℝ))
    (fun i => (sn Q O i : ℝ)) (uO F Q O) (vI F Q O) (Pin F Q O) (Pout F Q O) (mm F Q)
    hκ0 hκ1 hγ hγ1 hη hη1 (by exact_mod_cast hq)
    (by intro i _; simp only [Out, In, Finset.sum_range_succ]; ring)
    (by
      intro i hi
      show (Kn Q O (i + 1) : ℝ) = (Kn Q O i : ℝ) - (sn Q O i : ℝ)
      rw [Kn_succ Q O i (hQdisj i hi)]; push_cast; ring)
    (by
      intro i hi
      show ((l - i : ℕ) : ℝ) * (q : ℝ) ≤ (Kn Q O i : ℝ)
      exact_mod_cast Kn_ge Q O q l hO hQcard hQdisj i hi)
    (by
      intro i hi
      refine ⟨Nat.cast_nonneg _, ?_⟩
      show (sn Q O i : ℝ) ≤ (q : ℝ)
      have := Finset.card_le_card (Finset.inter_subset_left (s₁ := Q i) (s₂ := O))
      rw [hQcard i hi] at this
      exact_mod_cast this)
    (uO_nonneg F Q O hmono) (vI_nonneg F Q O hmono) (mm_nonneg F Q hmono)
    (fun i hi => round_ineq_aprime_run F Q O q l γ ηs β hγ hηs hF0 hγrat hηempty hinv hQdisj
      hgreedy hQne hO i hi)
    (fun i hi => (L6 i hi).2.1) (fun i hi => (L6 i hi).2.2.1)
    (fun i hi => (L6 i hi).2.2.2.1) (fun i hi => (L6 i hi).2.2.2.2)
  have hD0 : γ * ηs * F O - κ * Out F Q O 0 - In F Q O 0 = γ * ηs * F O := by
    simp [Out, In]
  have hK0 : (Kn Q O 0 : ℝ) = (q : ℝ) * l := by
    simp only [Kn, runA, Finset.sdiff_empty]; rw [hO]; push_cast; ring
  have hsum : ∑ i ∈ Finset.range l, (uO F Q O i + vI F Q O i) = F (runA Q l) := by
    rw [F_runA F Q O hF0 l, Out, In, Finset.sum_add_distrib]
  have hpos : 0 ≤ γ * ηs * F O := mul_nonneg (mul_nonneg hγ.le hηs) hFO
  rw [hD0, hK0, hsum, max_eq_right hpos] at hscalar
  have hx : (q : ℝ) * (γ * η) / ((q : ℝ) * l) = γ * η / l := by
    have hq' : (q : ℝ) ≠ 0 := by exact_mod_cast hq.ne'
    rw [mul_div_mul_left _ _ hq']
  rw [hx] at hscalar
  linarith

/-- **Theorem 2.** The same bound from the parameters of the whole function. -/
theorem theorem2 (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * ηs * phi (1 - ηs * (1 - β)) (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem2_run F Q O q l γ η ηs β hq hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ hγrat) (runSupermodRatio_of F Q q l η hηrat hQcard hQdisj)
    (runSuperadd_of F Q (q * l) l ηs hηempty) (runInvCurvature_of F Q l β hinv) hQcard hQdisj
    hgreedy hO

end WeaklyModularCurvature
