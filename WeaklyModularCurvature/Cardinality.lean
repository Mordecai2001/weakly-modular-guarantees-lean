import Mathlib

/-!
# Scalar core of Theorem 1 (cardinality constraint)

* `one_round`   : the one-round lemma, `u + (1-t) v ≥ min{g - t, (qg - st)/K} D`.
* `phi`, `phi_succ`, `phi_bounds`, `phi_key` : the potential and its three properties.
* `suffix_step` : the induction step of Theorem 1.
-/

noncomputable section

namespace WeaklyModularCurvature

/-! ### The one-round lemma -/

/-- One round. `P = P^in`, `Po = P^out`, `m = m_i`. Hypotheses are (a) in the form
`γ D ≤ X_i`, then (b), (c), (d). -/
theorem one_round (u v P Po m D t γ η q s K : ℝ)
    (hm : 0 ≤ m) (hγ : 0 < γ) (hη : 0 ≤ η)
    (hs0 : 0 ≤ s) (hsq : s ≤ q) (hK : 0 < K) (ht0 : 0 ≤ t) (htg : t ≤ γ * η)
    (ha : γ * D ≤ P + (K - s) * m) (hb : η * (P + Po) ≤ u + v)
    (hc : v ≤ P / γ) (hd1 : (q - s) * m ≤ Po) (hd2 : s * m ≤ P) :
    min (γ * η - t) ((q * γ * η - s * t) / K) * D ≤ u + (1 - t) * v := by
  set μ := min (γ * η - t) ((q * γ * η - s * t) / K) with hμ
  have hμ1 : μ ≤ γ * η - t := min_le_left _ _
  have hμ2 : μ ≤ (q * γ * η - s * t) / K := min_le_right _ _
  have hμ0 : 0 ≤ μ := by
    apply le_min (by linarith)
    apply div_nonneg _ hK.le
    have : s * t ≤ q * (γ * η) := mul_le_mul hsq htg ht0 (by linarith)
    nlinarith
  have hμK : μ * K ≤ q * γ * η - s * t := by
    have := (le_div_iff₀ hK).mp hμ2; linarith
  -- step 1: u + (1-t) v ≥ (η - t/γ) P + η (q-s) m
  have htv : t * v ≤ t * (P / γ) := mul_le_mul_of_nonneg_left hc ht0
  have hηPo : η * ((q - s) * m) ≤ η * Po := mul_le_mul_of_nonneg_left hd1 hη
  have step1 : (η - t / γ) * P + η * (q - s) * m ≤ u + (1 - t) * v := by
    have : t * (P / γ) = t / γ * P := by ring
    nlinarith
  -- step 2: a dual certificate for the two-vertex linear program
  have c1 : 0 ≤ μ / γ * (P + (K - s) * m - γ * D) :=
    mul_nonneg (div_nonneg hμ0 hγ.le) (by linarith)
  have c2 : 0 ≤ (η - t / γ - μ / γ) * (P - s * m) := by
    apply mul_nonneg _ (by linarith)
    have : t / γ + μ / γ ≤ η := by
      rw [← add_div, div_le_iff₀ hγ]; linarith
    linarith
  have c3 : 0 ≤ (η * (q - s) + (η - t / γ) * s - μ * K / γ) * m := by
    apply mul_nonneg _ hm
    have : (η * (q - s) + (η - t / γ) * s - μ * K / γ)
        = (q * γ * η - s * t - μ * K) / γ := by
      field_simp; ring
    rw [this]; apply div_nonneg _ hγ.le; linarith
  have ident : (η - t / γ) * P + η * (q - s) * m - μ * D
      = μ / γ * (P + (K - s) * m - γ * D) + (η - t / γ - μ / γ) * (P - s * m)
        + (η * (q - s) + (η - t / γ) * s - μ * K / γ) * m := by
    field_simp; ring
  linarith

/-! ### The potential `φ_r` -/

/-- The potential with step `x = q g / K`: `φ_r = (1 - (1 - c x)^r)/c`, and `r x` when `c = 0`. -/
def phi (c x : ℝ) (r : ℕ) : ℝ := if c = 0 then r * x else (1 - (1 - c * x) ^ r) / c

/-- Lemma (i): the one-round recursion. -/
lemma phi_succ (c x : ℝ) (r : ℕ) : phi c x (r + 1) = x + (1 - c * x) * phi c x r := by
  unfold phi
  split_ifs with h
  · subst h; push_cast; ring
  · field_simp; ring

lemma phi_zero (c x : ℝ) : phi c x 0 = 0 := by
  unfold phi; split_ifs <;> simp

/-- Lemma (ii): `0 ≤ φ_r ≤ r x` when `0 ≤ c`, `0 ≤ x` and `c x ≤ 1`. -/
lemma phi_bounds (c x : ℝ) (r : ℕ) (hc : 0 ≤ c) (hx : 0 ≤ x) (hcx : c * x ≤ 1) :
    0 ≤ phi c x r ∧ phi c x r ≤ r * x := by
  unfold phi
  split_ifs with h
  · exact ⟨by positivity, le_refl _⟩
  · have hcpos : 0 < c := lt_of_le_of_ne hc (Ne.symm h)
    have hB0 : 0 ≤ 1 - c * x := by linarith
    have hB1 : 1 - c * x ≤ 1 := by nlinarith
    have hpow1 : (1 - c * x) ^ r ≤ 1 := pow_le_one₀ hB0 hB1
    have hbern : 1 + (r : ℝ) * (-(c * x)) ≤ (1 + -(c * x)) ^ r :=
      one_add_mul_le_pow (by nlinarith) r
    have hbern' : 1 - (r : ℝ) * (c * x) ≤ (1 - c * x) ^ r := by
      have e : (1 + -(c * x)) = 1 - c * x := by ring
      rw [e] at hbern; linarith
    constructor
    · apply div_nonneg _ hcpos.le; linarith
    · rw [div_le_iff₀ hcpos]; nlinarith

/-- `A^{n+1} - B^{n+1} ≥ (n+1) B^n (A - B)` for `0 ≤ B ≤ A`. -/
lemma pow_sub_pow_ge (A B : ℝ) (hB : 0 ≤ B) (hBA : B ≤ A) (n : ℕ) :
    ((n : ℝ) + 1) * B ^ n * (A - B) ≤ A ^ (n + 1) - B ^ (n + 1) := by
  induction n with
  | zero => simp
  | succ m ih =>
    have hA : 0 ≤ A := le_trans hB hBA
    have hAB : 0 ≤ A - B := by linarith
    have hBm : 0 ≤ B ^ m := pow_nonneg hB m
    have e : A ^ (m + 1 + 1) - B ^ (m + 1 + 1)
        = A * (A ^ (m + 1) - B ^ (m + 1)) + B ^ (m + 1) * (A - B) := by ring
    rw [e]
    push_cast
    have h1 : ((m : ℝ) + 1) * B ^ (m + 1) * (A - B) ≤ A * (((m : ℝ) + 1) * B ^ m * (A - B)) := by
      have hpos : 0 ≤ ((m : ℝ) + 1) * B ^ m * (A - B) := by positivity
      have : ((m : ℝ) + 1) * B ^ (m + 1) * (A - B) = B * (((m : ℝ) + 1) * B ^ m * (A - B)) := by
        ring
      rw [this]
      exact mul_le_mul_of_nonneg_right hBA hpos
    have h2 : A * (((m : ℝ) + 1) * B ^ m * (A - B)) ≤ A * (A ^ (m + 1) - B ^ (m + 1)) :=
      mul_le_mul_of_nonneg_left ih hA
    nlinarith

/-- The scalar heart of Lemma (iii). -/
lemma key_ineq (A B c s K : ℝ) (n : ℕ) (hB0 : 0 ≤ B) (hBA : B ≤ A) (hA1 : A ≤ 1)
    (hK : 0 < K) (hs : 0 ≤ s) (hy : (1 - A) * K = (1 - B) * (K - s))
    (hc : (n : ℝ) * (1 - B) ≤ c) :
    (1 - c) * (1 - B ^ n) * s / K ≤ A * (A ^ n - B ^ n) := by
  rcases n with _ | m
  · simp
  · have hA : 0 ≤ A := le_trans hB0 hBA
    have hAB : (A - B) * K = (1 - B) * s := by linear_combination (-1 : ℝ) * hy
    have hpow := pow_sub_pow_ge A B hB0 hBA m
    have hBm : 0 ≤ B ^ m := pow_nonneg hB0 m
    have hB1 : B ≤ 1 := le_trans hBA hA1
    have h1B : 0 ≤ 1 - B ^ (m + 1) := by
      have := pow_le_one₀ hB0 hB1 (n := m + 1); linarith
    have hbern : 1 + ((m + 1 : ℕ) : ℝ) * (B - 1) ≤ (1 + (B - 1)) ^ (m + 1) :=
      one_add_mul_le_pow (by linarith) (m + 1)
    rw [show (1 + (B - 1)) = B by ring] at hbern
    push_cast at hbern hc
    have hAB' : B ^ (m + 1) ≤ A * B ^ m := by
      rw [pow_succ]; nlinarith
    have h1c : 1 - c ≤ A * B ^ m := by nlinarith
    have hABm : 0 ≤ A * B ^ m := mul_nonneg hA hBm
    have hbern2 : 1 - B ^ (m + 1) ≤ ((m : ℝ) + 1) * (1 - B) := by nlinarith
    rw [div_le_iff₀ hK]
    calc (1 - c) * (1 - B ^ (m + 1)) * s
        ≤ (A * B ^ m) * (1 - B ^ (m + 1)) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right h1c h1B) hs
      _ ≤ (A * B ^ m) * (((m : ℝ) + 1) * (1 - B)) * s :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hbern2 hABm) hs
      _ = A * (((m : ℝ) + 1) * B ^ m * (A - B)) * K := by
          linear_combination (-(A * B ^ m * ((m : ℝ) + 1))) * hAB
      _ ≤ A * (A ^ (m + 1) - B ^ (m + 1)) * K :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hpow hA) hK.le

/-- Lemma (iii): `(1 - c x₁)(ψ - φ') ≥ (1 - c) ψ s / K`, with `x₁ = qg/K`, `x₂ = qg/(K-s)`,
`φ' = φ_n(x₁)` and `ψ = φ_n(x₂)`. -/
lemma phi_key (c x1 x2 s K : ℝ) (n : ℕ) (hc0 : 0 ≤ c) (hc1 : c ≤ 1) (hx1 : 0 ≤ x1)
    (hx12 : x1 ≤ x2) (hcx2 : c * x2 ≤ 1) (hn : (n : ℝ) * x2 ≤ 1) (hK : 0 < K) (hs : 0 ≤ s)
    (hrel : x1 * K = x2 * (K - s)) :
    (1 - c) * phi c x2 n * s / K ≤ (1 - c * x1) * (phi c x2 n - phi c x1 n) := by
  unfold phi
  split_ifs with h
  · subst h
    have hdiff : (x2 - x1) * K = x2 * s := by linear_combination (-1 : ℝ) * hrel
    rw [div_le_iff₀ hK]
    have : ((n : ℝ) * x2) * s = (n : ℝ) * ((x2 - x1) * K) := by rw [hdiff]; ring
    nlinarith
  · have hcpos : 0 < c := lt_of_le_of_ne hc0 (Ne.symm h)
    have key := key_ineq (1 - c * x1) (1 - c * x2) c s K n (by linarith)
      (by nlinarith) (by nlinarith) hK hs
      (by linear_combination c * hrel) (by nlinarith)
    have e1 : (1 - c) * ((1 - (1 - c * x2) ^ n) / c) * s / K
        = ((1 - c) * (1 - (1 - c * x2) ^ n) * s / K) / c := by
      field_simp
    have e2 : (1 - c * x1) * ((1 - (1 - c * x2) ^ n) / c - (1 - (1 - c * x1) ^ n) / c)
        = ((1 - c * x1) * ((1 - c * x1) ^ n - (1 - c * x2) ^ n)) / c := by
      field_simp; ring
    rw [e1, e2]
    exact div_le_div_of_nonneg_right key hcpos.le

/-! ### The induction step of Theorem 1 -/

/-- Abstract step: from the one-round lemma, the recursion and the key inequality. -/
theorem step_abstract (u v D c ψ φ φ' g x s K : ℝ)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hD : 0 < D) (hc0 : 0 ≤ c) (hc1 : c ≤ 1)
    (hψ0 : 0 ≤ ψ) (hψg : ψ ≤ g) (hg1 : g ≤ 1) (hφg : φ ≤ g) (hK : 0 < K)
    (hrec : φ = x + (1 - c * x) * φ')
    (hkey : (1 - c) * ψ * s / K ≤ (1 - c * x) * (ψ - φ'))
    (hxK : x * K = q * g)
    (hR : ∀ t, 0 ≤ t → t ≤ g → min (g - t) ((q * g - s * t) / K) * D ≤ u + (1 - t) * v) :
    φ * D ≤ u + v + ψ * max 0 (D - c * u - v) := by
  by_cases hcase : D - c * u - v ≤ 0
  · rw [max_eq_left hcase]
    have : c * u ≤ u := by nlinarith
    nlinarith
  · have hcase : 0 < D - c * u - v := lt_of_not_ge hcase
    rw [max_eq_right hcase.le]
    have hcψ : c * ψ ≤ 1 := by nlinarith
    rcases eq_or_lt_of_le hcψ with heq | hlt
    · -- c ψ = 1 forces c = ψ = 1
      have hψ1 : ψ = 1 := by nlinarith
      have hc1' : c = 1 := by nlinarith
      subst hψ1; subst hc1'
      nlinarith
    · set t := (1 - c) * ψ / (1 - c * ψ) with ht
      have hpos : 0 < 1 - c * ψ := by linarith
      have ht0 : 0 ≤ t := div_nonneg (by nlinarith) hpos.le
      have hψ1 : ψ ≤ 1 := le_trans hψg hg1
      have htψ : t ≤ ψ := by
        rw [ht, div_le_iff₀ hpos]
        nlinarith [mul_nonneg (mul_nonneg hc0 hψ0) (sub_nonneg.mpr hψ1)]
      have hmul : (1 - c * ψ) * t = (1 - c) * ψ := by
        rw [ht]; field_simp
      clear_value t
      have hR' := hR t ht0 (le_trans htψ hψg)
      have hexpand : u + v + ψ * (D - c * u - v) = ψ * D + (1 - c * ψ) * (u + (1 - t) * v) := by
        have : (1 - c * ψ) * (1 - t) = 1 - ψ := by linarith [hmul]
        nlinarith
      rw [hexpand]
      have hR'' : (1 - c * ψ) * (min (g - t) ((q * g - s * t) / K) * D)
          ≤ (1 - c * ψ) * (u + (1 - t) * v) := mul_le_mul_of_nonneg_left hR' hpos.le
      rcases min_choice (g - t) ((q * g - s * t) / K) with hm | hm
      · rw [hm] at hR''
        -- ψ + (1 - cψ)(g - t) = g + cψ(1 - g) ≥ g ≥ φ
        have e1 : ψ + (1 - c * ψ) * (g - t) = g + c * ψ * (1 - g) := by
          linear_combination (-1 : ℝ) * hmul
        have : φ ≤ ψ + (1 - c * ψ) * (g - t) := by
          nlinarith [mul_nonneg (mul_nonneg hc0 hψ0) (sub_nonneg.mpr hg1)]
        nlinarith
      · rw [hm] at hR''
        -- ψ + (1 - cψ)(qg - st)/K - φ = (1 - c x)(ψ - φ') - (1 - c) ψ s / K ≥ 0
        have hx : x = q * g / K := by rw [eq_div_iff hK.ne']; exact hxK
        have hq : (q * g - s * t) / K = x - s * t / K := by rw [hx]; ring
        have e : ψ + (1 - c * ψ) * ((q * g - s * t) / K) - φ
            = (1 - c * x) * (ψ - φ') - (1 - c) * ψ * s / K := by
          rw [hq, hrec]
          linear_combination (-(s / K)) * hmul
        have : φ ≤ ψ + (1 - c * ψ) * ((q * g - s * t) / K) := by linarith
        nlinarith

end WeaklyModularCurvature
