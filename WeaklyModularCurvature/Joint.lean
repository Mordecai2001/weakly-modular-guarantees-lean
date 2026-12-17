import WeaklyModularCurvature.Credit

/-! # The joint recurrence and its comparison with the individual bounds. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-- The joint sequence: `y_0 = 0` and `y_{i+1} = y_i + (x/l) max{1 - a y_i, x - b y_i}`. -/
def jointY (a b x : ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => jointY a b x l i + x / l * max (1 - a * jointY a b x l i) (x - b * jointY a b x l i)

lemma jointY_succ (a b x : ℝ) (l i : ℕ) :
    jointY a b x l (i + 1) = jointY a b x l i
      + x / l * max (1 - a * jointY a b x l i) (x - b * jointY a b x l i) := rfl

/-- The joint bound is at least the bound of Theorem 1: `φ_i(a, x/l) ≤ y_i`. -/
lemma jointY_ge_phi_a (a b x : ℝ) (l : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : ∀ i, phi a (x / l) i ≤ jointY a b x l i := by
  intro i
  have hh0 : 0 ≤ x / l := div_nonneg hx0 (Nat.cast_nonneg l)
  have hh1 : x / l ≤ 1 := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h
      rw [div_le_one (by linarith)]; linarith
  have hah : 0 ≤ 1 - a * (x / l) := by nlinarith
  induction i with
  | zero => simp [phi_zero, jointY]
  | succ i ih =>
    rw [phi_succ, jointY_succ]
    have e1 : x / l * (1 - a * jointY a b x l i)
        ≤ x / l * max (1 - a * jointY a b x l i) (x - b * jointY a b x l i) :=
      mul_le_mul_of_nonneg_left (le_max_left _ _) hh0
    have e2 := mul_le_mul_of_nonneg_left ih hah
    nlinarith

/-- The joint bound is at least the bound of Theorem 2: `x φ_i(b, x/l) ≤ y_i`. -/
lemma jointY_ge_phi_b (a b x : ℝ) (l : ℕ) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x)
    (hx1 : x ≤ 1) : ∀ i, x * phi b (x / l) i ≤ jointY a b x l i := by
  intro i
  have hh0 : 0 ≤ x / l := div_nonneg hx0 (Nat.cast_nonneg l)
  have hh1 : x / l ≤ 1 := by
    rcases Nat.eq_zero_or_pos l with h | h
    · subst h; simp
    · have : (1 : ℝ) ≤ l := by exact_mod_cast h
      rw [div_le_one (by linarith)]; linarith
  have hbh : 0 ≤ 1 - b * (x / l) := by nlinarith
  induction i with
  | zero => simp [phi_zero, jointY]
  | succ i ih =>
    rw [phi_succ, jointY_succ]
    have e1 : x / l * (x - b * jointY a b x l i)
        ≤ x / l * max (1 - a * jointY a b x l i) (x - b * jointY a b x l i) :=
      mul_le_mul_of_nonneg_left (le_max_right _ _) hh0
    have e2 := mul_le_mul_of_nonneg_left ih hbh
    nlinarith

/-- **The joint bound is at least both bounds**: `max{φ_l(a), x φ_l(b)} ≤ y_l`. -/
theorem jointY_ge_max (a b x : ℝ) (l : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    max (phi a (x / l) l) (x * phi b (x / l) l) ≤ jointY a b x l l :=
  max_le (jointY_ge_phi_a a b x l ha0 ha1 hx0 hx1 l) (jointY_ge_phi_b a b x l hb0 hb1 hx0 hx1 l)

/-- The joint bound is at least both exponential bounds:
`max{(1/a)(1 - e^{-ax}), (x/b)(1 - e^{-bx})} ≤ y_l` for `l ≥ 1`. -/
theorem jointY_ge_max_Phi (a b x : ℝ) (l : ℕ) (hl : 0 < l) (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    max (Phi a x) (x * Phi b x) ≤ jointY a b x l l := by
  refine le_trans (max_le_max (Phi_le_phi a x l ha0 ha1 hx1 hl)
    (mul_le_mul_of_nonneg_left (Phi_le_phi b x l hb0 hb1 hx1 hl) hx0)) ?_
  exact jointY_ge_max a b x l ha0 ha1 hb0 hb1 hx0 hx1

/-- **One step of Proof II.** With `r ≥ 1` rounds left, `K ≥ r q` items of `O` missing and
`s ≤ q` of them chosen, let `E ≥ 0`, `M = max(E, W)` and `K E ≥ r q M`. If `e ≥ 0` and
`K z ≥ -q M + (K - q) e`, then `E' = E + z ≥ 0` and `(K - s) E' ≥ (r - 1) q max(E', W')` with
`W' = W + θ z + (1 - θ) e`, `θ = s/q`. The key identity is
`(K - rs)(K - q) - K(r - 1)(q - s) = (K - rq)(K - s)`. -/
lemma joint_step (q K r s E W e z : ℝ) (hq : 0 < q) (hr : 1 ≤ r) (hKr : r * q ≤ K)
    (hsq : s ≤ q) (hE : 0 ≤ E) (hinv : r * q * max E W ≤ K * E) (he : 0 ≤ e)
    (hz : -(q * max E W) + (K - q) * e ≤ K * z) :
    0 ≤ E + z ∧
      (r - 1) * q * max (E + z) (W + s / q * z + (1 - s / q) * e) ≤ (K - s) * (E + z) := by
  obtain ⟨M, hM⟩ : ∃ M, M = max E W := ⟨_, rfl⟩
  rw [← hM] at hinv hz
  have hEM : E ≤ M := hM ▸ le_max_left _ _
  have hWM : W ≤ M := hM ▸ le_max_right _ _
  have hM0 : 0 ≤ M := le_trans hE hEM
  have hrq : q ≤ r * q := by nlinarith
  have hK : 0 < K := by linarith
  have hKs : 0 ≤ K - s := by linarith
  have hrs : r * s ≤ r * q := mul_le_mul_of_nonneg_left hsq (by linarith)
  have hKrs : 0 ≤ K - r * s := by linarith
  -- `K (E + z) ≥ (r - 1) q M + (K - q) e ≥ 0`
  have h1 : (r - 1) * q * M + (K - q) * e ≤ K * (E + z) := by linarith
  have hE' : 0 ≤ E + z := by
    have h2 : 0 ≤ (r - 1) * q * M := mul_nonneg (mul_nonneg (by linarith) hq.le) hM0
    have h3 : 0 ≤ (K - q) * e := mul_nonneg (by linarith) he
    exact le_of_mul_le_mul_left (by linarith) hK
  have hrq0 : 0 ≤ (r - 1) * q := mul_nonneg (by linarith) hq.le
  refine ⟨hE', ?_⟩
  rw [mul_max_of_nonneg _ _ hrq0]
  refine max_le ?_ ?_
  · have : 0 ≤ (K - s - (r - 1) * q) * (E + z) := mul_nonneg (by linarith) hE'
    linarith
  · have eW : (r - 1) * q * (W + s / q * z + (1 - s / q) * e)
        = (r - 1) * q * W + (r - 1) * s * z + (r - 1) * (q - s) * e := by
      field_simp
    rw [eW]
    have p1 : (K - s) * (r * q * M) ≤ (K - s) * (K * E) := mul_le_mul_of_nonneg_left hinv hKs
    have p2 : K * (r - 1) * q * W ≤ K * (r - 1) * q * M :=
      mul_le_mul_of_nonneg_left hWM (mul_nonneg (mul_nonneg hK.le (by linarith)) hq.le)
    have p3 : (K - r * s) * (-(q * M) + (K - q) * e) ≤ (K - r * s) * (K * z) :=
      mul_le_mul_of_nonneg_left hz hKrs
    have p4 : 0 ≤ (K - r * q) * (K - s) * e := mul_nonneg (mul_nonneg (by linarith) hKs) he
    have hX : 0 ≤ K * ((K - s) * (E + z)
        - ((r - 1) * q * W + (r - 1) * s * z + (r - 1) * (q - s) * e)) := by
      linarith
    have hX' := le_of_mul_le_mul_left (by linarith : K * 0 ≤ K * ((K - s) * (E + z)
        - ((r - 1) * q * W + (r - 1) * s * z + (r - 1) * (q - s) * e))) hK
    linarith

/-- **The joint bound is at least the new Theorems 1 and 2**, with `x = γη`,
`a = 1 - (1-α)/η` and `1 - α ≤ η ≤ 1`. -/
theorem joint_bound_ge_credit (γ η α β : ℝ) (l : ℕ) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1) :
    max (phi (1 - (1 - α) / η) (γ * η / l) l) (γ * η * phi β (γ * η / l) l)
      ≤ jointY (1 - (1 - α) / η) β (γ * η) l l := by
  obtain ⟨ha0, ha1, -⟩ := credit_a_facts α η hα1 hαη
  have hη : 0 ≤ η := by linarith
  exact jointY_ge_max _ β (γ * η) l ha0 ha1 hβ0 hβ1 (mul_nonneg hγ.le hη) (by nlinarith)

end WeaklyModularCurvature
