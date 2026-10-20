import WeaklyModularCurvature.TwoBounds

/-!
# The steps of the framework (Sections 2 and 3)

* `chain_rule` is the chain rule of gains and `telescoping` is Eq. (1).
* `gap_recursion_gap` is Lemma 1.
* `curvature_step` is Lemma 4, `averaging_step` is Lemma 2 and `superadd_step` is Lemma 5.
  Lemma 3 is `batch_step` in `TwoBounds.lean`.
* `total_curvature_dr` is the first step of the proof of K2: on a submodular function the
  total curvature of Conforti and Cornuéjols satisfies Definition 3.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-! ### The chain rule and Eq. (1) -/

/-- **The chain rule.** `ρ_{T ∪ T'}(S) = ρ_T(S) + ρ_{T'}(S ∪ T)`. -/
theorem chain_rule (F : Finset V → ℝ) (S T T' : Finset V) :
    F (S ∪ (T ∪ T')) - F S = (F (S ∪ T) - F S) + (F (S ∪ T ∪ T') - F (S ∪ T)) := by
  rw [Finset.union_assoc]; ring

/-- **Eq. (1), telescoping.** Adding the items `t 0, …, t (m-1)` one at a time gives
`ρ_T(S) = Σ_i ρ_{t_i}(S ∪ T_i)` with `T = {t_0, …, t_{m-1}}` and `T_i = {t_0, …, t_{i-1}}`. -/
theorem telescoping (F : Finset V → ℝ) (S : Finset V) (t : ℕ → V) (m : ℕ) :
    F (S ∪ (range m).image t) - F S
      = ∑ i ∈ range m, gain F (S ∪ (range i).image t) (t i) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ← ih, Finset.range_add_one, Finset.image_insert,
      Finset.union_insert]
    unfold gain
    ring

/-! ### Lemma 1 -/

/-- **Lemma 1, the gap recursion.** If `θ D_i ≤ R_i` and `D_{i+1} = D_i - c R_i` in every
round, with `c ≥ 0` and `c θ ≤ 1`, then `D_l ≤ (1 - cθ)^l D_0`. The rounds are numbered from
`0` here, so `D 0` is the gap `D_1` of the paper. -/
theorem gap_recursion_gap (D R : ℕ → ℝ) (θ c : ℝ) (l : ℕ) (hc : 0 ≤ c) (hcθ : c * θ ≤ 1)
    (hgap : ∀ i < l, θ * D i ≤ R i) (hrec : ∀ i < l, D (i + 1) = D i - c * R i) :
    D l ≤ (1 - c * θ) ^ l * D 0 := by
  have h1 : 0 ≤ 1 - c * θ := by linarith
  suffices h : ∀ n ≤ l, D n ≤ (1 - c * θ) ^ n * D 0 from h l le_rfl
  intro n
  induction n with
  | zero => intro _; simp
  | succ n ih =>
    intro hn
    have ih' := ih (by omega)
    have hg := mul_le_mul_of_nonneg_left (hgap n (by omega)) hc
    have hstep : D (n + 1) ≤ (1 - c * θ) * D n := by
      rw [hrec n (by omega)]; nlinarith
    calc D (n + 1) ≤ (1 - c * θ) * D n := hstep
      _ ≤ (1 - c * θ) * ((1 - c * θ) ^ n * D 0) := mul_le_mul_of_nonneg_left ih' h1
      _ = (1 - c * θ) ^ (n + 1) * D 0 := by ring

/-! ### Lemmas 2, 4 and 5 -/

/-- **Lemma 4, the curvature step.** Under Definition 3, every set `A` disjoint from `O` satisfies
`F(O) + (1-α) F(A) ≤ F(A ∪ O)`. -/
theorem curvature_step (F : Finset V → ℝ) (α : ℝ) (hF0 : F ∅ = 0)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (A O : Finset V) (hAO : Disjoint A O) :
    F O + (1 - α) * F A ≤ F (A ∪ O) := by
  have h := set_curv F α hcurv A ∅ O (Finset.empty_subset O) hAO
  rw [Finset.empty_union, hF0, sub_zero, Finset.union_comm] at h
  linarith

/-- **Lemma 2, the averaging step.** `(1/k) Σ_{o ∈ O \ A_i} ρ_o(A_i) ≤ P_i/q`, written as
`q Σ_{o ∈ O \ A_i} ρ_o(A_i) ≤ k P_i` with `k = q l` and `P_i = Σ_{a ∈ Q_i} ρ_a(A_i)`. -/
theorem averaging_step (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) (hq : 0 < q) (i : ℕ) (hi : i < l) :
    (q : ℝ) * ∑ o ∈ O \ runA Q i, gain F (runA Q i) o
      ≤ ((q : ℝ) * l) * ∑ a ∈ Q i, gain F (runA Q i) a := by
  have hdisj := hQdisj i hi
  have hne : (Q i).Nonempty := by rw [← Finset.card_pos, hQcard i hi]; exact hq
  have hgs := greedy_sum F Q O i hdisj (hgreedy i hi) hne
  have hsplit : ∑ a ∈ Q i, gain F (runA Q i) a = Pin F Q O i + Pout F Q O i := by
    unfold Pin Pout; exact (Finset.sum_inter_add_sum_sdiff _ _ _).symm
  have hdout : ((q : ℝ) - (sn Q O i : ℝ)) * mm F Q i ≤ Pout F Q O i := by
    have h := Finset.card_nsmul_le_sum (Q i \ O) (gain F (runA Q i)) (mm F Q i)
      (fun a ha => mm_le F Q i a (Finset.sdiff_subset ha))
    rw [nsmul_eq_mul] at h
    have hcd := Finset.card_sdiff_add_card_inter (Q i) O
    rw [hQcard i hi] at hcd
    have hcast : ((Q i \ O).card : ℝ) = (q : ℝ) - (sn Q O i : ℝ) := by
      unfold sn; rw [← hcd]; push_cast; ring
    rw [hcast] at h
    unfold Pout; exact h
  have hdin : (sn Q O i : ℝ) * mm F Q i ≤ Pin F Q O i := by
    have h := Finset.card_nsmul_le_sum (Q i ∩ O) (gain F (runA Q i)) (mm F Q i)
      (fun a ha => mm_le F Q i a (Finset.inter_subset_left ha))
    rw [nsmul_eq_mul] at h
    unfold sn Pin; exact h
  have hK : (Kn Q O (i + 1) : ℝ) + (sn Q O i : ℝ) ≤ (q : ℝ) * l := by
    have h1 := Kn_succ Q O i hdisj
    have h2 : Kn Q O i ≤ q * l := by
      unfold Kn; rw [← hO]; exact Finset.card_le_card Finset.sdiff_subset
    have : Kn Q O (i + 1) + sn Q O i ≤ q * l := by omega
    exact_mod_cast this
  have hm := mm_nonneg F Q hmono i
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
  have hq0 : (0 : ℝ) ≤ q := Nat.cast_nonneg q
  have key : (q : ℝ) * (Pin F Q O i + (Kn Q O (i + 1) : ℝ) * mm F Q i)
      ≤ ((q : ℝ) * l) * (Pin F Q O i + Pout F Q O i) := by
    nlinarith [mul_nonneg (mul_nonneg hq0 (sub_nonneg.2 hl1)) (sub_nonneg.2 hdin),
      mul_nonneg (mul_nonneg hq0 (le_trans zero_le_one hl1)) (sub_nonneg.2 hdout),
      mul_nonneg (mul_nonneg hq0 hm) (sub_nonneg.2 hK)]
  rw [hsplit]
  have := mul_le_mul_of_nonneg_left hgs hq0
  linarith

/-- **Lemma 5, the superadditivity step.** Under Definitions 1 and 4 and Definition 2 at
`S = ∅`, every set `A` disjoint from `O` satisfies `F(A ∪ O) ≥ η_∅(1-β) F(A) + γ η_∅ F(O)`.
Here `ηs` is `η_∅`. -/
theorem superadd_step (F : Finset V → ℝ) (k : ℕ) (γ ηs β : ℝ) (hηs : 0 ≤ ηs)
    (hF0 : F ∅ = 0)
    (hγrat : ∀ S T, Disjoint S T → T.card ≤ k →
      γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηempty : ∀ T : Finset V, ηs * ∑ j ∈ T, gain F ∅ j ≤ F (∅ ∪ T) - F ∅)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (A O : Finset V) (hAO : Disjoint A O) (hO : O.card ≤ k) :
    ηs * (1 - β) * F A + γ * ηs * F O ≤ F (A ∪ O) := by
  have hE := hηempty (A ∪ O)
  rw [Finset.empty_union, hF0, sub_zero, Finset.sum_union hAO] at hE
  have hA := set_inv_curv F β hinv A ∅ (Finset.disjoint_empty_right A)
  rw [Finset.empty_union, hF0, sub_zero] at hA
  have hγO := hγrat ∅ O (Finset.disjoint_empty_left O) hO
  rw [Finset.empty_union, hF0, sub_zero] at hγO
  have h1 := mul_le_mul_of_nonneg_left hA hηs
  have h2 := mul_le_mul_of_nonneg_left hγO hηs
  nlinarith

/-! ### Total curvature -/

/-- **K2, first step.** For a submodular `F` on a finite ground set, the total curvature `c`,
given by `(1-c) ρ_j(∅) ≤ ρ_j(V \ {j})` for every `j`, satisfies Definition 3 with `α = c`. -/
theorem total_curvature_dr [Fintype V] (F : Finset V → ℝ) (c : ℝ) (hc1 : c ≤ 1)
    (hsub : ∀ S U j, S ⊆ U → j ∉ U → gain F U j ≤ gain F S j)
    (htot : ∀ j, (1 - c) * gain F ∅ j ≤ gain F (Finset.univ.erase j) j) :
    ∀ S U j, S ⊆ U → j ∉ U → (1 - c) * gain F S j ≤ gain F U j := by
  intro S U j hSU hjU
  have hjS : j ∉ S := fun h => hjU (hSU h)
  have h1 := hsub ∅ S j (Finset.empty_subset _) hjS
  have h2 := htot j
  have h3 := hsub U (Finset.univ.erase j) j
    (fun x hx => Finset.mem_erase.2 ⟨fun h => hjU (by rw [← h]; exact hx), Finset.mem_univ x⟩)
    (Finset.notMem_erase j _)
  have h4 : (1 - c) * gain F S j ≤ (1 - c) * gain F ∅ j :=
    mul_le_mul_of_nonneg_left h1 (by linarith)
  linarith

end WeaklyModularCurvature
