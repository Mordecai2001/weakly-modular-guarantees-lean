import WeaklyModularCurvature.Cardinality
import WeaklyModularCurvature.Phi

/-! # Scalar credit inequalities and the suffix induction. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

/-- Lemma B.5 (i) to (iii) in the form that the one-round lemma uses, with `x₁ = qx/K`,
`φ = φ_{n+1}(K)`, `φ' = φ_n(K)` and `ψ = φ_n(K - s)`. -/
lemma phi_step_facts (c x q K s : ℝ) (n : ℕ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) (hq : 0 < q) (hs0 : 0 ≤ s) (hsq : s ≤ q) (hKr : ((n : ℝ) + 1) * q ≤ K) :
    0 < K ∧ q * x / K * K = q * x ∧ q * x / K ≤ x ∧
    0 ≤ phi c (q * x / K) (n + 1) ∧ phi c (q * x / K) (n + 1) ≤ x ∧
    0 ≤ phi c (q * x / (K - s)) n ∧ phi c (q * x / (K - s)) n ≤ x ∧
    (1 - c) * phi c (q * x / (K - s)) n * s / K
      ≤ (1 - c * (q * x / K)) * (phi c (q * x / (K - s)) n - phi c (q * x / K) n) := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK : 0 < K := by nlinarith
  set x1 := q * x / K with hx1def
  have hx1K : x1 * K = q * x := by rw [hx1def]; field_simp
  have hx10 : 0 ≤ x1 := div_nonneg (mul_nonneg hq.le hx0) hK.le
  have hrx1 : ((n : ℝ) + 1) * x1 ≤ x := by
    have : ((n : ℝ) + 1) * x1 * K ≤ x * K := by rw [mul_assoc, hx1K]; nlinarith
    exact le_of_mul_le_mul_right this hK
  have hx1x : x1 ≤ x := by nlinarith
  have hcx1 : c * x1 ≤ 1 := by nlinarith
  obtain ⟨hφ0, hφle⟩ := phi_bounds c x1 (n + 1) hc0 hx10 hcx1
  push_cast at hφle
  set x2 := q * x / (K - s) with hx2def
  have hψfacts : 0 ≤ phi c x2 n ∧ phi c x2 n ≤ x ∧
      (1 - c) * phi c x2 n * s / K ≤ (1 - c * x1) * (phi c x2 n - phi c x1 n) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [phi_zero, hx0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have hKs : 0 < K - s := by nlinarith
      have hx2K : x2 * (K - s) = q * x := by rw [hx2def]; field_simp
      have hx20 : 0 ≤ x2 := div_nonneg (mul_nonneg hq.le hx0) hKs.le
      have hnx2 : (n : ℝ) * x2 ≤ x := by
        have : (n : ℝ) * x2 * (K - s) ≤ x * (K - s) := by rw [mul_assoc, hx2K]; nlinarith
        exact le_of_mul_le_mul_right this hKs
      have hx2le : x2 ≤ x := by nlinarith
      have hcx2 : c * x2 ≤ 1 := by nlinarith
      have hx12 : x1 ≤ x2 := by
        have : x1 * K = x2 * (K - s) := by rw [hx1K, hx2K]
        nlinarith
      obtain ⟨hψ0, hψle⟩ := phi_bounds c x2 n hc0 hx20 hcx2
      refine ⟨hψ0, le_trans hψle hnx2, ?_⟩
      exact phi_key c x1 x2 s K n hc0 hc1 hx10 hx12 hcx2 (by linarith) hK hs0
        (by rw [hx1K, hx2K])
  exact ⟨hK, hx1K, hx1x, hφ0, le_trans hφle hrx1, hψfacts⟩

/-- **Lemma B.4, one round.** Let `φ = φ_{n+1}(K)` and `ψ = φ_n(K - s)` (Lemma B.5 with `c` and
`x = γη`), `0 ≤ D ≤ X/γ` with `X = P^in + (K - s) m`, `R ≥ η(P^in + P^out)`,
`P^out ≥ (q - s) m`, `P^in ≥ s m` and `λ ≥ η(1 - c)`. Then
`R + ψ(D - R + λ P^out) ≥ φ D`. -/
theorem one_round_credit (c x lam γ η q K s R P Po m D : ℝ) (n : ℕ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hγ : 0 < γ) (hη : 0 ≤ η) (hx : x = γ * η) (hx1 : x ≤ 1)
    (hq : 0 < q) (hs0 : 0 ≤ s) (hsq : s ≤ q) (hKr : ((n : ℝ) + 1) * q ≤ K)
    (hlam : η * (1 - c) ≤ lam) (hm : 0 ≤ m) (hD : 0 ≤ D)
    (ha : γ * D ≤ P + (K - s) * m) (hb : η * (P + Po) ≤ R)
    (hd1 : (q - s) * m ≤ Po) (hd2 : s * m ≤ P) :
    phi c (q * x / K) (n + 1) * D ≤ R + phi c (q * x / (K - s)) n * (D - R + lam * Po) := by
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg hγ.le hη
  obtain ⟨hK, hx1K, -, -, hφx, hψ0, hψx, hkey⟩ :=
    phi_step_facts c x q K s n hc0 hc1 hx0 hx1 hq hs0 hsq hKr
  set x1 := q * x / K with hx1def
  have hrec : phi c x1 (n + 1) = x1 + (1 - c * x1) * phi c x1 n := phi_succ c x1 n
  obtain ⟨φ, hφdef⟩ : ∃ φ, φ = phi c x1 (n + 1) := ⟨_, rfl⟩
  obtain ⟨ψ, hψdef⟩ : ∃ ψ, ψ = phi c (q * x / (K - s)) n := ⟨_, rfl⟩
  obtain ⟨φ', hφ'def⟩ : ∃ φ', φ' = phi c x1 n := ⟨_, rfl⟩
  rw [← hφdef, ← hψdef]
  rw [← hφdef] at hφx
  rw [← hψdef] at hψ0 hψx
  rw [← hψdef, ← hφ'def] at hkey
  rw [← hφdef, ← hφ'def] at hrec
  have hψ1 : ψ ≤ 1 := le_trans hψx hx1
  have hcψ : c * ψ ≤ 1 := by nlinarith
  have hPo : 0 ≤ Po := le_trans (mul_nonneg (by linarith) hm) hd1
  have hh : 0 ≤ P - s * m := by linarith
  -- the left side is at least `ψ D + η[(1-ψ) h + {q(1 - cψ) - s(1-c)ψ} m]`
  have hlow : ψ * D + η * ((1 - ψ) * (P - s * m) + (q * (1 - c * ψ) - s * (1 - c) * ψ) * m)
      ≤ R + ψ * (D - R + lam * Po) := by
    have e1 : (1 - ψ) * (η * (P + Po)) ≤ (1 - ψ) * R :=
      mul_le_mul_of_nonneg_left hb (by linarith)
    have e2 : ψ * (η * (1 - c)) * Po ≤ ψ * lam * Po :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlam hψ0) hPo
    have e3 : η * (1 - c * ψ) * ((q - s) * m) ≤ η * (1 - c * ψ) * Po :=
      mul_le_mul_of_nonneg_left hd1 (mul_nonneg hη (by linarith))
    nlinarith
  rcases le_or_gt φ ψ with hφψ | hφψ
  · have hbr : 0 ≤ η * ((1 - ψ) * (P - s * m) + (q * (1 - c * ψ) - s * (1 - c) * ψ) * m) := by
      apply mul_nonneg hη
      apply add_nonneg (mul_nonneg (by linarith) hh)
      apply mul_nonneg _ hm
      have : s * (1 - c) * ψ ≤ q * (1 - c) * ψ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hsq (by linarith)) hψ0
      nlinarith
    have : φ * D ≤ ψ * D := mul_le_mul_of_nonneg_right hφψ hD
    linarith
  · -- `K(φ - ψ) ≤ x[q(1 - cψ) - s(1-c)ψ]`, from Lemma B.5 (i) and (iii) and `x ≤ 1`
    have hkeyK : (1 - c) * ψ * s ≤ K * ((1 - c * x1) * (ψ - φ')) := by
      have := (div_le_iff₀ hK).mp hkey
      linarith
    have hid : x * (q * (1 - c * ψ) - s * (1 - c) * ψ) - K * (φ - ψ)
        = K * ((1 - c * x1) * (ψ - φ')) - x * ((1 - c) * ψ * s) := by
      rw [hrec]; linear_combination (-(1 - c * ψ)) * hx1K
    have hK1 : K * (φ - ψ) ≤ x * (q * (1 - c * ψ) - s * (1 - c) * ψ) := by
      have h0 : 0 ≤ (1 - c) * ψ * s := mul_nonneg (mul_nonneg (by linarith) hψ0) hs0
      have : x * ((1 - c) * ψ * s) ≤ (1 - c) * ψ * s := mul_le_of_le_one_left h0 hx1
      linarith
    -- `φ - ψ ≤ x(1 - ψ)`, from `φ ≤ x ≤ 1`
    have h2 : φ - ψ ≤ x * (1 - ψ) := by
      have : x * ψ ≤ ψ := mul_le_of_le_one_left hψ0 hx1
      have e : x * (1 - ψ) = x - x * ψ := by ring
      linarith
    have hγD : γ * ((φ - ψ) * D) ≤ (φ - ψ) * (P - s * m + K * m) := by
      have h := mul_le_mul_of_nonneg_left ha (show 0 ≤ φ - ψ by linarith)
      have e1 : γ * ((φ - ψ) * D) = (φ - ψ) * (γ * D) := by ring
      have e2 : (φ - ψ) * (P - s * m + K * m) = (φ - ψ) * (P + (K - s) * m) := by ring
      rw [e1, e2]; exact h
    have e4 : (φ - ψ) * (P - s * m) ≤ x * (1 - ψ) * (P - s * m) :=
      mul_le_mul_of_nonneg_right h2 hh
    have e5 : K * (φ - ψ) * m ≤ x * (q * (1 - c * ψ) - s * (1 - c) * ψ) * m :=
      mul_le_mul_of_nonneg_right hK1 hm
    have hfin : γ * ((φ - ψ) * D)
        ≤ γ * (η * ((1 - ψ) * (P - s * m) + (q * (1 - c * ψ) - s * (1 - c) * ψ) * m)) :=
      calc γ * ((φ - ψ) * D) ≤ (φ - ψ) * (P - s * m + K * m) := hγD
        _ = (φ - ψ) * (P - s * m) + K * (φ - ψ) * m := by ring
        _ ≤ x * (1 - ψ) * (P - s * m) + x * (q * (1 - c * ψ) - s * (1 - c) * ψ) * m :=
          add_le_add e4 e5
        _ = γ * (η * ((1 - ψ) * (P - s * m) + (q * (1 - c * ψ) - s * (1 - c) * ψ) * m)) := by
          rw [hx]; ring
    have h6 := le_of_mul_le_mul_left hfin hγ
    have e6 : φ * D = ψ * D + (φ - ψ) * D := by ring
    linarith

/-- **Lemma B.6, backward induction.** Under the round inequalities of Lemma B.3 in every round
and `D_{i+1} = D_i - R_i + λ P^out_i`, every suffix of the run gains
`Σ_{j ≥ i} R_j ≥ max(0, D_i) φ_{l-i}(K_i)`, with `φ` of Lemma B.5 for `c` and `x = γη`. -/
theorem suffix_credit (c lam γ η q : ℝ) (l : ℕ) (D Kc s R P Po m : ℕ → ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hq : 0 < q) (hlam : η * (1 - c) ≤ lam)
    (hD : ∀ i < l, D (i + 1) = D i - R i + lam * Po i)
    (hK : ∀ i < l, Kc (i + 1) = Kc i - s i)
    (hKl : ∀ i ≤ l, ((l - i : ℕ) : ℝ) * q ≤ Kc i)
    (hs : ∀ i < l, 0 ≤ s i ∧ s i ≤ q) (hR : ∀ i < l, 0 ≤ R i) (hm : ∀ i < l, 0 ≤ m i)
    (ha : ∀ i < l, γ * D i ≤ P i + (Kc i - s i) * m i)
    (hb : ∀ i < l, η * (P i + Po i) ≤ R i)
    (hd1 : ∀ i < l, (q - s i) * m i ≤ Po i) (hd2 : ∀ i < l, s i * m i ≤ P i)
    (i : ℕ) (hi : i ≤ l) :
    max 0 (D i) * phi c (q * (γ * η) / Kc i) (l - i) ≤ ∑ j ∈ Finset.Ico i l, R j := by
  set x := γ * η with hx
  have hx0 : 0 ≤ x := mul_nonneg hγ.le hη
  have hx1 : x ≤ 1 := by nlinarith
  have hsum0 : ∀ i, 0 ≤ ∑ j ∈ Finset.Ico i l, R j := fun i =>
    Finset.sum_nonneg (fun j hj => hR j (Finset.mem_Ico.mp hj).2)
  have claim : ∀ n, n ≤ l → max 0 (D (l - n)) * phi c (q * x / Kc (l - n)) n
      ≤ ∑ j ∈ Finset.Ico (l - n) l, R j := by
    intro n
    induction n with
    | zero => intro _; simp [phi_zero]
    | succ n ih =>
      intro hn
      set j := l - (n + 1) with hj
      have hjl : j < l := by omega
      have hidx : j + 1 = l - n := by omega
      have hKj : ((n : ℝ) + 1) * q ≤ Kc j := by
        have := hKl j hjl.le
        rw [show l - j = n + 1 by omega] at this
        push_cast at this; linarith
      have hsum : ∑ i ∈ Finset.Ico j l, R i = R j + ∑ i ∈ Finset.Ico (j + 1) l, R i :=
        Finset.sum_eq_sum_Ico_succ_bot hjl _
      rw [hsum]
      have hS := ih (by omega)
      rw [← hidx, hD j hjl, hK j hjl] at hS
      rcases le_or_gt (D j) 0 with hDj | hDj
      · rw [max_eq_left hDj, zero_mul]
        have := hsum0 (j + 1)
        linarith [hR j hjl]
      · rw [max_eq_right hDj.le, mul_comm]
        obtain ⟨-, -, -, -, -, hψ0, -, -⟩ := phi_step_facts c x q (Kc j) (s j) n hc0 hc1 hx0
          hx1 hq (hs j hjl).1 (hs j hjl).2 hKj
        have hS' : phi c (q * x / (Kc j - s j)) n * (D j - R j + lam * Po j)
            ≤ ∑ i ∈ Finset.Ico (j + 1) l, R i := by
          have : phi c (q * x / (Kc j - s j)) n * (D j - R j + lam * Po j)
              ≤ max 0 (D j - R j + lam * Po j) * phi c (q * x / (Kc j - s j)) n := by
            rw [mul_comm]; exact mul_le_mul_of_nonneg_right (le_max_right _ _) hψ0
          linarith
        have h4 := one_round_credit c x lam γ η q (Kc j) (s j) (R j) (P j) (Po j) (m j) (D j) n
          hc0 hc1 hγ hη hx hx1 hq (hs j hjl).1 (hs j hjl).2 hKj hlam (hm j hjl) hDj.le
          (ha j hjl) (hb j hjl) (hd1 j hjl) (hd2 j hjl)
        linarith
  have := claim (l - i) (by omega)
  rwa [show l - (l - i) = i by omega] at this

/-- **Lemma B.1, scalar form.** The whole run gains `Σ_i R_i ≥ max(0, D_1) φ_l(k)` with
`K_1 = k = q l`, so `φ_l(k) = (1/c)[1 - (1 - cγη/l)^l]`. -/
theorem gap_credit_scalar (c lam γ η q : ℝ) (l : ℕ) (D Kc s R P Po m : ℕ → ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hq : 0 < q) (hlam : η * (1 - c) ≤ lam)
    (hD : ∀ i < l, D (i + 1) = D i - R i + lam * Po i)
    (hK0 : Kc 0 = q * l) (hK : ∀ i < l, Kc (i + 1) = Kc i - s i)
    (hKl : ∀ i ≤ l, ((l - i : ℕ) : ℝ) * q ≤ Kc i)
    (hs : ∀ i < l, 0 ≤ s i ∧ s i ≤ q) (hR : ∀ i < l, 0 ≤ R i) (hm : ∀ i < l, 0 ≤ m i)
    (ha : ∀ i < l, γ * D i ≤ P i + (Kc i - s i) * m i)
    (hb : ∀ i < l, η * (P i + Po i) ≤ R i)
    (hd1 : ∀ i < l, (q - s i) * m i ≤ Po i) (hd2 : ∀ i < l, s i * m i ≤ P i) :
    max 0 (D 0) * phi c (γ * η / l) l ≤ ∑ i ∈ Finset.range l, R i := by
  have h := suffix_credit c lam γ η q l D Kc s R P Po m hc0 hc1 hγ hγ1 hη hη1 hq hlam hD hK hKl
    hs hR hm ha hb hd1 hd2 0 (Nat.zero_le l)
  have hx : q * (γ * η) / Kc 0 = γ * η / l := by
    rw [hK0, mul_div_mul_left _ _ hq.ne']
  rw [hx, Nat.sub_zero, ← Finset.range_eq_Ico] at h
  exact h

end WeaklyModularCurvature
