import WeaklyModularCurvature.Corollaries
import WeaklyModularCurvature.Phi

/-!
# The batch step, the proofs of Section 4 and Corollary 3

Section 4 of the paper proves Theorems 1 and 2 with a gap recursion, for runs in which no
round chooses an item of `O`. This file checks that argument.

* `batch_step` is Lemma 3.
* `gap_recursion` is the recursion `F(A_{i+1}) ≥ x τ F(O) + (1 - c x) F(A_i)` in the form
  that the proofs use. Lemma 1 itself is `gap_recursion_gap` in `Steps.lean`.
* `no_overlap` combines them for every pair `(τ, c)` with `F(A_i ∪ O) ≥ τ F(O) + (1 - c) Out_i`,
  and `theorem1_no_overlap` and `theorem2_no_overlap` apply it to the two pairs.

`Phi_le_phi` turns the finite bounds into exponential ones. `four_parameter` and
`four_parameter_exp` are Corollary 3, the larger of the two bounds. The general case, where
rounds may choose items of `O`, is `theorem1` and `theorem2` (Lemma 6).
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-! ### The batch step -/

/-- **Inequality (c), the batch step, along the run.** `q γ η (F(A_i ∪ O) - F(A_i)) ≤ k R_i`
with `k = q l` and `R_i = F(A_{i+1}) - F(A_i)`, from Definitions 1 and 2 at the sets of the run. -/
theorem batch_step_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η : ℝ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hq : 0 < q) (i : ℕ) (hi : i < l) :
    (q : ℝ) * γ * η * (F (runA Q i ∪ O) - F (runA Q i))
      ≤ ((q : ℝ) * l) * (F (runA Q (i + 1)) - F (runA Q i)) := by
  -- (b) and (d) of the round inequalities do not use the curvature, so take `α = 1`
  have hcurv1 : RunCurvature F Q (q * l) l 1 := by
    intro _ _ t _ S U _ _ _ _ _; rw [sub_self, zero_mul]; exact gain_nonneg F hmono U t
  obtain ⟨-, hb, -, hdout, hdin⟩ := round_ineqs_run F Q O q l γ η 1 hγ hγrat hηrat hcurv1
    hQcard hQdisj hgreedy hO hF0 hq i hi
  have hdisj := hQdisj i hi
  have hne : (Q i).Nonempty := by rw [← Finset.card_pos, hQcard i hi]; exact hq
  -- `γ (F(A ∪ O) - F(A)) ≤ Σ_{o ∈ O \ A} ρ_o(A) ≤ P^in + K_{i+1} m`
  have hT : Disjoint (runA Q i) (O \ runA Q i) := Finset.disjoint_sdiff
  have hcardT : (O \ runA Q i).card ≤ q * l := by
    rw [← hO]; exact Finset.card_le_card Finset.sdiff_subset
  have hg := hγrat i hi (O \ runA Q i) hT hcardT
  rw [Finset.union_sdiff_self_eq_union] at hg
  have hgs := greedy_sum F Q O i hdisj (hgreedy i hi) hne
  -- `K_{i+1} + s_i = K_i ≤ q l`
  have hK : (Kn Q O (i + 1) : ℝ) + (sn Q O i : ℝ) ≤ (q : ℝ) * l := by
    have h1 := Kn_succ Q O i hdisj
    have h2 : Kn Q O i ≤ q * l := by
      unfold Kn; rw [← hO]; exact Finset.card_le_card Finset.sdiff_subset
    have : Kn Q O (i + 1) + sn Q O i ≤ q * l := by omega
    exact_mod_cast this
  have hR : uO F Q O i + vI F Q O i = F (runA Q (i + 1)) - F (runA Q i) := by
    unfold uO vI; ring
  have hm := mm_nonneg F Q hmono i
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  -- `q (P^in + K_{i+1} m) ≤ q l (P^in + P^out)`, the average of the `k` largest gains is at
  -- most the average of the `q` largest
  have key : (q : ℝ) * (Pin F Q O i + (Kn Q O (i + 1) : ℝ) * mm F Q i)
      ≤ ((q : ℝ) * l) * (Pin F Q O i + Pout F Q O i) := by
    nlinarith [mul_nonneg (mul_nonneg hq0 (sub_nonneg.2 hl1)) (sub_nonneg.2 hdin),
      mul_nonneg (mul_nonneg hq0 (le_trans zero_le_one hl1)) (sub_nonneg.2 hdout),
      mul_nonneg (mul_nonneg hq0 hm) (sub_nonneg.2 hK)]
  have s1 : (q : ℝ) * η * (γ * (F (runA Q i ∪ O) - F (runA Q i)))
      ≤ (q : ℝ) * η * (Pin F Q O i + (Kn Q O (i + 1) : ℝ) * mm F Q i) :=
    mul_le_mul_of_nonneg_left (le_trans hg hgs) (mul_nonneg hq0 hη)
  have s2 := mul_le_mul_of_nonneg_left key hη
  have s3 := mul_le_mul_of_nonneg_left hb (mul_nonneg hq0 (le_trans zero_le_one hl1))
  nlinarith

/-- **Inequality (c), the batch step**, from the parameters of the whole function. -/
theorem batch_step (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η : ℝ) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hq : 0 < q) (i : ℕ) (hi : i < l) :
    (q : ℝ) * γ * η * (F (runA Q i ∪ O) - F (runA Q i))
      ≤ ((q : ℝ) * l) * (F (runA Q (i + 1)) - F (runA Q i)) :=
  batch_step_run F Q O q l γ η hγ hη hF0 hmono (runSubmodRatio_of F Q (q * l) l γ hγrat)
    (runSupermodRatio_of F Q q l η hηrat hQcard hQdisj) hQcard hQdisj hgreedy hO hq i hi

/-! ### Runs that choose no item of `O` -/

/-- A run whose rounds choose no item of `O` credits nothing to inside items, so
`Out_i = F(A_i)`. -/
lemma Out_eq_of_disjoint (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (hF0 : F ∅ = 0) (l : ℕ) (hno : ∀ i < l, Disjoint (Q i) O) (i : ℕ) (hi : i ≤ l) :
    Out F Q O i = F (runA Q i) := by
  have hIn : In F Q O i = 0 := by
    unfold In
    apply Finset.sum_eq_zero
    intro r hr
    rw [Finset.mem_range] at hr
    unfold vI
    rw [Finset.disjoint_iff_inter_eq_empty.1 (hno r (by omega)), Finset.union_empty, sub_self]
  rw [F_runA F Q O hF0 i, hIn, add_zero]

/-- **The gap recursion.** If every round gains at least the fraction `x` of the gap
`τX - c f(i)`, then `f(l) ≥ φ_l τX` with `φ_l = (1/c)[1 - (1 - c x)^l]`, and `l x` when
`c = 0`. -/
lemma gap_recursion (τX c x : ℝ) (f : ℕ → ℝ) (l : ℕ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hx1 : x ≤ 1) (hf0 : f 0 = 0)
    (hstep : ∀ i < l, x * (τX - c * f i) ≤ f (i + 1) - f i) :
    phi c x l * τX ≤ f l := by
  suffices h : ∀ n ≤ l, phi c x n * τX ≤ f n from h l le_rfl
  intro n
  induction n with
  | zero => intro _; rw [phi_zero, zero_mul, hf0]
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hs := hstep n (by omega)
    rw [phi_succ]
    have hcx : 0 ≤ 1 - c * x := by nlinarith
    have := mul_le_mul_of_nonneg_left ih' hcx
    nlinarith

/-- **The argument of Section 4.** Let the rounds of a run choose no item of `O`, and let
`(τ, c)` satisfy `F(A_i ∪ O) ≥ τ F(O) + (1 - c) Out_i` in every round. Then batch greedy
secures `F(A_l) ≥ (τ/c)[1 - (1 - cγη/l)^l] F(O)`, with Definitions 1 and 2 at the sets of the
run. -/
theorem no_overlap_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η τ c : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hno : ∀ i < l, Disjoint (Q i) O)
    (hpair : ∀ i < l, τ * F O + (1 - c) * Out F Q O i ≤ F (runA Q i ∪ O)) :
    phi c (γ * η / l) l * (τ * F O) ≤ F (runA Q l) := by
  rcases Nat.eq_zero_or_pos l with hl | hl
  · subst hl; simp [phi_zero, runA, hF0]
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  have hq' : (0 : ℝ) < q := by exact_mod_cast hq
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  apply gap_recursion (τ * F O) c (γ * η / l) (fun i => F (runA Q i)) l hc0 hc1 ?_
    (by simp [runA, hF0]) ?_
  · rw [div_le_one hl']
    have : γ * η ≤ 1 := by nlinarith
    linarith
  · intro i hi
    have hb := batch_step_run F Q O q l γ η hγ hη hF0 hmono hγrat hηrat hQcard hQdisj hgreedy
      hO hq i hi
    have hp := hpair i hi
    rw [Out_eq_of_disjoint F Q O hF0 l hno i hi.le] at hp
    have h1 : (q : ℝ) * γ * η * (τ * F O - c * F (runA Q i))
        ≤ (q : ℝ) * γ * η * (F (runA Q i ∪ O) - F (runA Q i)) :=
      mul_le_mul_of_nonneg_left (by linarith) (mul_nonneg (mul_nonneg hq'.le hγ.le) hη)
    have h2 := le_trans h1 hb
    change γ * η / l * (τ * F O - c * F (runA Q i)) ≤ F (runA Q (i + 1)) - F (runA Q i)
    have e : γ * η / l * (τ * F O - c * F (runA Q i))
        = (q : ℝ) * γ * η * (τ * F O - c * F (runA Q i)) / ((q : ℝ) * l) := by
      field_simp
    rw [e, div_le_iff₀ (mul_pos hq' hl')]
    linarith

/-- **Theorem 1 for runs that choose no item of `O`**, from the pair `(1, α)`, with the
parameters along the run. -/
theorem theorem1_no_overlap_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η α : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvature F Q (q * l) l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hno : ∀ i < l, Disjoint (Q i) O) :
    phi α (γ * η / l) l * F O ≤ F (runA Q l) := by
  have h := no_overlap_run F Q O q l γ η 1 α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono
    hγrat hηrat hQcard hQdisj hgreedy hO hno (fun i hi => by
      have := curv_accum_run F Q O α (q * l) l hcurv hQdisj (le_of_eq hO) i hi.le
      linarith)
  rwa [one_mul] at h

/-- **Theorem 2 for runs that choose no item of `O`**, from the pair
`(γ ηs, 1 - ηs(1-β))`, with the parameters along the run. -/
theorem theorem2_no_overlap_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η ηs β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l ηs) (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hno : ∀ i < l, Disjoint (Q i) O) :
    γ * ηs * phi (1 - ηs * (1 - β)) (γ * η / l) l * F O ≤ F (runA Q l) := by
  have hc0 : 0 ≤ 1 - ηs * (1 - β) := by
    have : ηs * (1 - β) ≤ 1 := by nlinarith
    linarith
  have hc1 : 1 - ηs * (1 - β) ≤ 1 := by
    have : 0 ≤ ηs * (1 - β) := mul_nonneg hηs (by linarith)
    linarith
  have h := no_overlap_run F Q O q l γ η (γ * ηs) (1 - ηs * (1 - β)) hq hγ hγ1 hη hη1
    hc0 hc1 hF0 hmono hγrat hηrat hQcard hQdisj hgreedy hO hno
    (fun i hi => by
      have := superadd_bound_run F Q O (q * l) l γ ηs β hηs hF0 hγrat hηempty hinv hQdisj
        (le_of_eq hO) i hi
      have e : (1 - (1 - ηs * (1 - β))) * Out F Q O i = ηs * (1 - β) * Out F Q O i := by ring
      linarith)
  linarith

/-- **The argument of Section 4**, from the parameters of the whole function. -/
theorem no_overlap (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η τ c : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hno : ∀ i < l, Disjoint (Q i) O)
    (hpair : ∀ i < l, τ * F O + (1 - c) * Out F Q O i ≤ F (runA Q i ∪ O)) :
    phi c (γ * η / l) l * (τ * F O) ≤ F (runA Q l) :=
  no_overlap_run F Q O q l γ η τ c hq hγ hγ1 hη hη1 hc0 hc1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ hγrat) (runSupermodRatio_of F Q q l η hηrat hQcard hQdisj)
    hQcard hQdisj hgreedy hO hno hpair

/-- **Theorem 1 for runs that choose no item of `O`**, from the pair `(1, α)`. -/
theorem theorem1_no_overlap (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hno : ∀ i < l, Disjoint (Q i) O) :
    phi α (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem1_no_overlap_run F Q O q l γ η α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ hγrat) (runSupermodRatio_of F Q q l η hηrat hQcard hQdisj)
    (runCurvature_of F Q (q * l) l α hcurv) hQcard hQdisj hgreedy hO hno

/-- **Theorem 2 for runs that choose no item of `O`**, from the pair
`(γ ηs, 1 - ηs(1-β))`. -/
theorem theorem2_no_overlap (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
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
    (hO : O.card = q * l) (hno : ∀ i < l, Disjoint (Q i) O) :
    γ * ηs * phi (1 - ηs * (1 - β)) (γ * η / l) l * F O ≤ F (runA Q l) :=
  theorem2_no_overlap_run F Q O q l γ η ηs β hq hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ hγrat) (runSupermodRatio_of F Q q l η hηrat hQcard hQdisj)
    (runSuperadd_of F Q (q * l) l ηs hηempty) (runInvCurvature_of F Q l β hinv) hQcard hQdisj
    hgreedy hO hno

/-! ### Exponential forms and Corollary 3 -/

/-- The finite bound is at least the exponential one: `Φ_c(t) ≤ φ_l(c, t/l)` for
`c ∈ [0, 1]` and `t ≤ 1`. -/
lemma Phi_le_phi (c t : ℝ) (l : ℕ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (ht1 : t ≤ 1)
    (hl : 0 < l) : Phi c t ≤ phi c (t / l) l := by
  have hl' : (0 : ℝ) < l := by exact_mod_cast hl
  unfold Phi phi
  split_ifs with h
  · have : (l : ℝ) * (t / l) = t := by field_simp
    linarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h)
    apply div_le_div_of_nonneg_right _ hcpos.le
    have hle : c * t ≤ (l : ℝ) := by
      have : c * t ≤ 1 := by nlinarith
      have : (1 : ℝ) ≤ l := by exact_mod_cast hl
      linarith
    have hb := Real.one_sub_div_pow_le_exp_neg (n := l) hle
    have e : c * (t / l) = c * t / l := by ring
    rw [e]
    linarith

/-- **Theorem 1 along the run, exponential form**:
`F(A_l) ≥ Φ_α(γη) F(O) = (1/α)(1 - e^{-αγη}) F(O)`, which is `γη F(O)` for `α = 0`. -/
theorem theorem1_run_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvature F Q (q * l) l α)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    Phi α (γ * η) * F O ≤ F (runA Q l) := by
  have h := theorem1_run F Q O q l γ η α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat hηrat hcurv
    hQcard hQdisj hgreedy hO
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hp := Phi_le_phi α (γ * η) l hα0 hα1 (by nlinarith) hl
  nlinarith

/-- **Theorem 2 along the run, exponential form**: `F(A_l) ≥ γ ηs Φ_c(γη) F(O)` with
`c = 1 - ηs(1-β)`. -/
theorem theorem2_run_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l ηs) (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    γ * ηs * Phi (1 - ηs * (1 - β)) (γ * η) * F O ≤ F (runA Q l) := by
  have h := theorem2_run F Q O q l γ η ηs β hq hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0 hmono hγrat
    hηrat hηempty hinv hQcard hQdisj hgreedy hO
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hc0 : 0 ≤ 1 - ηs * (1 - β) := by
    have : ηs * (1 - β) ≤ 1 := by nlinarith
    linarith
  have hc1 : 1 - ηs * (1 - β) ≤ 1 := by
    have : 0 ≤ ηs * (1 - β) := mul_nonneg hηs (by linarith)
    linarith
  have hp := Phi_le_phi (1 - ηs * (1 - β)) (γ * η) l hc0 hc1 (by nlinarith) hl
  have hγηs : 0 ≤ γ * ηs := mul_nonneg hγ.le hηs
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hFO) hγηs
  nlinarith

/-- **Corollary 3 along the run.** Batch greedy secures the larger of the finite bounds of
Theorems 1 and 2, with the parameters along the run. -/
theorem four_parameter_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l ηs) (hcurv : RunCurvature F Q (q * l) l α)
    (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (phi α (γ * η / l) l) (γ * ηs * phi (1 - ηs * (1 - β)) (γ * η / l) l) * F O
      ≤ F (runA Q l) := by
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have h1 := theorem1_run F Q O q l γ η α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat hηrat hcurv
    hQcard hQdisj hgreedy hO
  have h2 := theorem2_run F Q O q l γ η ηs β hq hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0 hmono hγrat
    hηrat hηempty hinv hQcard hQdisj hgreedy hO
  rw [max_mul_of_nonneg _ _ hFO]
  exact max_le h1 h2

/-- **Corollary 3 along the run, exponential form.** -/
theorem four_parameter_run_exp (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs α β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hηempty : RunSuperadd F Q (q * l) l ηs) (hcurv : RunCurvature F Q (q * l) l α)
    (hinv : RunInvCurvature F Q l β)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (Phi α (γ * η)) (γ * ηs * Phi (1 - ηs * (1 - β)) (γ * η)) * F O
      ≤ F (runA Q l) := by
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have h1 := theorem1_run_Phi F Q O q l γ η α hq hl hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat
    hηrat hcurv hQcard hQdisj hgreedy hO
  have h2 := theorem2_run_Phi F Q O q l γ η ηs β hq hl hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0
    hmono hγrat hηrat hηempty hinv hQcard hQdisj hgreedy hO
  rw [max_mul_of_nonneg _ _ hFO]
  exact max_le h1 h2

/-- **Theorem 1, exponential form**, for every `α ∈ [0, 1]`:
`F(A_l) ≥ Φ_α(γη) F(O) = (1/α)(1 - e^{-αγη}) F(O)`, which is `γη F(O)` for `α = 0`. -/
theorem theorem1_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    Phi α (γ * η) * F O ≤ F (runA Q l) := by
  have h := theorem1 F Q O q l γ η α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat hηrat hcurv
    hQcard hQdisj hgreedy hO
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hp := Phi_le_phi α (γ * η) l hα0 hα1 (by nlinarith) hl
  nlinarith

/-- **Theorem 2, exponential form**: `F(A_l) ≥ γ ηs Φ_c(γη) F(O)` with
`c = 1 - ηs(1-β)`, which is `(γ ηs/c)(1 - e^{-cγη}) F(O)` for `c > 0`. -/
theorem theorem2_Phi (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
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
    γ * ηs * Phi (1 - ηs * (1 - β)) (γ * η) * F O ≤ F (runA Q l) := by
  have h := theorem2 F Q O q l γ η ηs β hq hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0 hmono hγrat
    hηrat hηempty hinv hQcard hQdisj hgreedy hO
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have hc0 : 0 ≤ 1 - ηs * (1 - β) := by
    have : ηs * (1 - β) ≤ 1 := by nlinarith
    linarith
  have hc1 : 1 - ηs * (1 - β) ≤ 1 := by
    have : 0 ≤ ηs * (1 - β) := mul_nonneg hηs (by linarith)
    linarith
  have hp := Phi_le_phi (1 - ηs * (1 - β)) (γ * η) l hc0 hc1 (by nlinarith) hl
  have hγηs : 0 ≤ γ * ηs := mul_nonneg hγ.le hηs
  have := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hp hFO) hγηs
  nlinarith

/-- **Corollary 3.** Batch greedy secures the larger of the finite bounds of Theorems 1
and 2. -/
theorem four_parameter (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (phi α (γ * η / l) l) (γ * ηs * phi (1 - ηs * (1 - β)) (γ * η / l) l) * F O
      ≤ F (runA Q l) := by
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have h1 := theorem1 F Q O q l γ η α hq hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat hηrat hcurv
    hQcard hQdisj hgreedy hO
  have h2 := theorem2 F Q O q l γ η ηs β hq hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0 hmono hγrat
    hηrat hηempty hinv hQcard hQdisj hgreedy hO
  rw [max_mul_of_nonneg _ _ hFO]
  exact max_le h1 h2

/-- **Corollary 3, exponential form.** -/
theorem four_parameter_exp (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η ηs α β : ℝ) (hq : 0 < q) (hl : 0 < l) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η)
    (hη1 : η ≤ 1) (hηs : 0 ≤ ηs) (hηs1 : ηs ≤ 1) (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β ≤ 1) (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ q * l →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηrat : ∀ S T, Disjoint S T → T.card ≤ q →
      η * ∑ j ∈ T, gain F S j ≤ F (S ∪ T) - F S)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    max (Phi α (γ * η)) (γ * ηs * Phi (1 - ηs * (1 - β)) (γ * η)) * F O
      ≤ F (runA Q l) := by
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have h1 := theorem1_Phi F Q O q l γ η α hq hl hγ hγ1 hη hη1 hα0 hα1 hF0 hmono hγrat hηrat
    hcurv hQcard hQdisj hgreedy hO
  have h2 := theorem2_Phi F Q O q l γ η ηs β hq hl hγ hγ1 hη hη1 hηs hηs1 hβ0 hβ1 hF0 hmono
    hγrat hηrat hηempty hinv hQcard hQdisj hgreedy hO
  rw [max_mul_of_nonneg _ _ hFO]
  exact max_le h1 h2

end WeaklyModularCurvature
