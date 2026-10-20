import WeaklyModularCurvature.Cardinality

/-!
# From the round inequalities to Lemma A.1 (Appendix A)

Rounds are indexed `i = 0, …, l-1` (round `i+1` of the note). For every round the
hypotheses are the round inequalities (a) to (d) of Lemma A.3, stated for real numbers:
`P = P^in`, `Po = P^out`, `m`, the credited gains `u`, `v`, the number `s` of optimal items
chosen and the number `Kc` of optimal items still missing.
-/

noncomputable section

namespace WeaklyModularCurvature

/-- The one-round lemma with `g = γ η`. -/
theorem one_round_g (u v P Po m D t γ η q s K : ℝ)
    (hm : 0 ≤ m) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hsq : s ≤ q) (hK : 0 < K) (ht0 : 0 ≤ t) (htg : t ≤ γ * η)
    (ha : γ * D ≤ P + (K - s) * m) (hb : η * (P + Po) ≤ u + v)
    (hc : v ≤ P / γ) (hd1 : (q - s) * m ≤ Po) (hd2 : s * m ≤ P) :
    min (γ * η - t) ((q * (γ * η) - s * t) / K) * D ≤ u + (1 - t) * v := by
  have := one_round u v P Po m D t γ η q s K hm hγ hη hs0 hsq hK ht0 htg ha hb hc hd1 hd2
  rwa [show q * (γ * η) = q * γ * η by ring]

/-- Concrete induction step of Theorem 1 with the potential `phi`. -/
theorem suffix_step (c g q K s u v D Snext : ℝ) (n : ℕ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hg0 : 0 ≤ g) (hg1 : g ≤ 1) (hq : 0 < q)
    (hs0 : 0 ≤ s) (hsq : s ≤ q) (hKr : ((n : ℝ) + 1) * q ≤ K) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hR : ∀ t, 0 ≤ t → t ≤ g → min (g - t) ((q * g - s * t) / K) * D ≤ u + (1 - t) * v)
    (hS : max 0 (D - c * u - v) * phi c (q * g / (K - s)) n ≤ Snext) :
    max 0 D * phi c (q * g / K) (n + 1) ≤ u + v + Snext := by
  have hn0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have hK : 0 < K := by nlinarith
  set x1 := q * g / K with hx1
  have hx1K : x1 * K = q * g := by rw [hx1]; field_simp
  have hx10 : 0 ≤ x1 := div_nonneg (mul_nonneg hq.le hg0) hK.le
  have hrx1 : ((n : ℝ) + 1) * x1 ≤ g := by
    have : ((n : ℝ) + 1) * x1 * K ≤ g * K := by rw [mul_assoc, hx1K]; nlinarith
    exact le_of_mul_le_mul_right this hK
  have hx1g : x1 ≤ g := by nlinarith
  have hcx1 : c * x1 ≤ 1 := by nlinarith
  obtain ⟨hφ0, hφle⟩ := phi_bounds c x1 (n + 1) hc0 hx10 hcx1
  push_cast at hφle
  have hφg : phi c x1 (n + 1) ≤ g := le_trans hφle hrx1
  -- ψ and the key inequality
  set x2 := q * g / (K - s) with hx2
  have hψfacts : 0 ≤ phi c x2 n ∧ phi c x2 n ≤ g ∧
      (1 - c) * phi c x2 n * s / K ≤ (1 - c * x1) * (phi c x2 n - phi c x1 n) := by
    rcases Nat.eq_zero_or_pos n with h0 | hpos
    · subst h0
      simp [phi_zero, hg0]
    · have hn1 : (1 : ℝ) ≤ n := by exact_mod_cast hpos
      have hKs : 0 < K - s := by nlinarith
      have hx2K : x2 * (K - s) = q * g := by rw [hx2]; field_simp
      have hx20 : 0 ≤ x2 := div_nonneg (mul_nonneg hq.le hg0) hKs.le
      have hnx2 : (n : ℝ) * x2 ≤ g := by
        have : (n : ℝ) * x2 * (K - s) ≤ g * (K - s) := by rw [mul_assoc, hx2K]; nlinarith
        exact le_of_mul_le_mul_right this hKs
      have hx2le : x2 ≤ g := by nlinarith
      have hcx2 : c * x2 ≤ 1 := by nlinarith
      have hx12 : x1 ≤ x2 := by
        have : x1 * K = x2 * (K - s) := by rw [hx1K, hx2K]
        nlinarith
      obtain ⟨hψ0, hψle⟩ := phi_bounds c x2 n hc0 hx20 hcx2
      refine ⟨hψ0, le_trans hψle hnx2, ?_⟩
      exact phi_key c x1 x2 s K n hc0 hc1 hx10 hx12 hcx2 (by linarith) hK hs0
        (by rw [hx1K, hx2K])
  obtain ⟨hψ0, hψg, hkey⟩ := hψfacts
  have hrec : phi c x1 (n + 1) = x1 + (1 - c * x1) * phi c x1 n := phi_succ c x1 n
  rcases le_or_gt D 0 with hD | hD
  · rw [max_eq_left hD, zero_mul]
    have : 0 ≤ max 0 (D - c * u - v) * phi c x2 n := mul_nonneg (le_max_left _ _) hψ0
    linarith
  · rw [max_eq_right hD.le]
    have hstep := step_abstract u v D c (phi c x2 n) (phi c x1 (n + 1)) (phi c x1 n) g x1 s K
      hu hv hD hc0 hc1 hψ0 hψg hg1 hφg hK hrec hkey hx1K hR
    rw [mul_comm] at hS
    linarith

/-- **Theorem 1, scalar form.** If every round satisfies the round inequalities for a valid
pair `(τ, c)` (the gap `D` evolves as `D_{i+1} = D_i - c u_i - v_i`), the total gain is at
least `max(0, D_0) φ_l(k)`. -/
theorem theorem1_scalar (c γ η q : ℝ) (l : ℕ) (D Kc s u v P Po m : ℕ → ℝ)
    (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη : 0 ≤ η) (hη1 : η ≤ 1)
    (hq : 0 < q)
    (hD : ∀ i < l, D (i + 1) = D i - c * u i - v i)
    (hK : ∀ i < l, Kc (i + 1) = Kc i - s i)
    (hKl : ∀ i ≤ l, ((l - i : ℕ) : ℝ) * q ≤ Kc i)
    (hs : ∀ i < l, 0 ≤ s i ∧ s i ≤ q) (hu : ∀ i, 0 ≤ u i) (hv : ∀ i, 0 ≤ v i)
    (hm : ∀ i, 0 ≤ m i)
    (ha : ∀ i < l, γ * D i ≤ P i + (Kc i - s i) * m i)
    (hb : ∀ i < l, η * (P i + Po i) ≤ u i + v i) (hc : ∀ i < l, v i ≤ P i / γ)
    (hd1 : ∀ i < l, (q - s i) * m i ≤ Po i) (hd2 : ∀ i < l, s i * m i ≤ P i) :
    max 0 (D 0) * phi c (q * (γ * η) / Kc 0) l ≤ ∑ i ∈ Finset.range l, (u i + v i) := by
  set g := γ * η with hg
  have hg0 : 0 ≤ g := mul_nonneg hγ.le hη
  have hg1 : g ≤ 1 := by nlinarith
  have claim : ∀ k, k ≤ l →
      max 0 (D (l - k)) * phi c (q * g / Kc (l - k)) k
        ≤ ∑ i ∈ Finset.Ico (l - k) l, (u i + v i) := by
    intro k
    induction k with
    | zero => intro _; simp [phi_zero]
    | succ k ih =>
      intro hk
      set j := l - (k + 1) with hj
      have hjl : j < l := by omega
      have hidx : j + 1 = l - k := by omega
      have hKj : ((k : ℝ) + 1) * q ≤ Kc j := by
        have := hKl j hjl.le
        rw [show l - j = k + 1 by omega] at this
        push_cast at this; linarith
      have hsum : ∑ i ∈ Finset.Ico j l, (u i + v i)
          = (u j + v j) + ∑ i ∈ Finset.Ico (j + 1) l, (u i + v i) :=
        Finset.sum_eq_sum_Ico_succ_bot hjl _
      rw [hsum]
      have hR : ∀ t, 0 ≤ t → t ≤ g →
          min (g - t) ((q * g - s j * t) / Kc j) * D j ≤ u j + (1 - t) * v j := by
        intro t ht0 htg
        have hKpos : 0 < Kc j := by nlinarith
        exact one_round_g (u j) (v j) (P j) (Po j) (m j) (D j) t γ η q (s j) (Kc j) (hm j) hγ
          hη (hs j hjl).1 (hs j hjl).2 hKpos ht0 htg (ha j hjl) (hb j hjl) (hc j hjl)
          (hd1 j hjl) (hd2 j hjl)
      have hS := ih (by omega)
      rw [← hidx, hD j hjl, hK j hjl] at hS
      have := suffix_step c g q (Kc j) (s j) (u j) (v j) (D j)
        (∑ i ∈ Finset.Ico (j + 1) l, (u i + v i)) k hc0 hc1 hg0 hg1 hq (hs j hjl).1
        (hs j hjl).2 hKj (hu j) (hv j) hR hS
      linarith
  have := claim l le_rfl
  simpa using this

end WeaklyModularCurvature
