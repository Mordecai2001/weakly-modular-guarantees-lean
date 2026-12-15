import WeaklyModularCurvature.Credit

/-!
# The joint bound (Theorem 3)

Both gap bounds of Lemma B.2 hold in the same run, so the stronger estimate can be used in
every round. With `x = γη`, `h = x/l`, `a = 1 - (1-α)/η` and `b = β`, put
`y_0 = 0` and `y_{i+1} = y_i + h · max{1 - a y_i, x - b y_i}`. Then every run of batch greedy
secures `F(A_l) ≥ y_l F(O)`, and `y_l` is at least each of the bounds of Theorems 1 and 2.

* `jointY` is the sequence `y` and `jointY_bounds` gives `0 ≤ y_i ≤ i h ≤ x`.
* `joint_step` is the step of Proof II: it preserves the invariant `E ≥ 0`, `K E ≥ r q M`.
* `joint_scalar` is the scalar form of the theorem (Proofs I and II).
* `joint_bound_run` and `joint_bound` are Theorem 3 for runs and for the whole function.
* `jointY_ge_phi_a`, `jointY_ge_phi_b` and `jointY_ge_max` compare with Theorems 1 and 2.

Rounds are indexed from `0`, so `y i` is the value after `i` rounds.
-/

noncomputable section

open Finset

namespace WeaklyModularCurvature

variable {V : Type*} [DecidableEq V]

/-! ### The sequence `y` -/

/-- The joint sequence: `y_0 = 0` and `y_{i+1} = y_i + (x/l) max{1 - a y_i, x - b y_i}`. -/
def jointY (a b x : ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | i + 1 => jointY a b x l i + x / l * max (1 - a * jointY a b x l i) (x - b * jointY a b x l i)

lemma jointY_zero (a b x : ℝ) (l : ℕ) : jointY a b x l 0 = 0 := rfl

lemma jointY_succ (a b x : ℝ) (l i : ℕ) :
    jointY a b x l (i + 1) = jointY a b x l i
      + x / l * max (1 - a * jointY a b x l i) (x - b * jointY a b x l i) := rfl

/-- `0 ≤ y_i ≤ i x/l` for `i ≤ l`, so `y_i ≤ x`. -/
lemma jointY_bounds (a b x : ℝ) (l : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ i ≤ l, 0 ≤ jointY a b x l i ∧ jointY a b x l i ≤ i * (x / l) := by
  intro i
  induction i with
  | zero => intro _; simp [jointY]
  | succ i ih =>
    intro hi
    obtain ⟨h0, h1⟩ := ih (by omega)
    have hl : (0 : ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hh0 : 0 ≤ x / l := div_nonneg hx0 hl.le
    have hil : (i : ℝ) + 1 ≤ l := by exact_mod_cast hi
    have hlx : (l : ℝ) * (x / l) = x := by field_simp
    have hyx : jointY a b x l i ≤ x := by
      have : (i : ℝ) * (x / l) ≤ l * (x / l) := mul_le_mul_of_nonneg_right (by linarith) hh0
      linarith
    rw [jointY_succ]
    have hay : a * jointY a b x l i ≤ jointY a b x l i := mul_le_of_le_one_left h0 ha1
    have hby : 0 ≤ b * jointY a b x l i := mul_nonneg hb0 h0
    have hay0 : 0 ≤ a * jointY a b x l i := mul_nonneg ha0 h0
    have hg0 : 0 ≤ max (1 - a * jointY a b x l i) (x - b * jointY a b x l i) :=
      le_trans (by linarith) (le_max_left _ _)
    have hg1 : max (1 - a * jointY a b x l i) (x - b * jointY a b x l i) ≤ 1 :=
      max_le (by linarith) (by linarith)
    have e1 := mul_le_mul_of_nonneg_left hg1 hh0
    have e0 := mul_nonneg hh0 hg0
    push_cast
    constructor
    · linarith
    · linarith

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

/-! ### The step of Proof II -/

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

/-! ### Theorem 3, scalar form -/

/-- **Theorem 3, scalar form (Proofs I and II).** Let the rounds satisfy (1)
`γ G_i ≤ P^in_i + (K_i - s_i) m_i`, the batch inequality `R_i ≥ η(P^in_i + P^out_i)`,
`P^out_i ≥ (q - s_i) m_i`, `P^in_i ≥ s_i m_i`, and the two gap bounds
`G_i ≥ F(O) + η(1-a) Σ_{j<i} P^out_j - F(A_i)` and
`G_i ≥ γη F(O) + η(1-b) Σ_{j<i} P^out_j - F(A_i)`. Then `F(A_l) ≥ y_l F(O)`. -/
theorem joint_scalar (a b γ η q Φ : ℝ) (l : ℕ) (Fs G P Po m s Kc : ℕ → ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hq : 0 < q) (hΦ : 0 ≤ Φ) (hF0 : Fs 0 = 0)
    (hK0 : Kc 0 = q * l) (hK : ∀ i < l, Kc (i + 1) = Kc i - s i)
    (hKl : ∀ i ≤ l, ((l - i : ℕ) : ℝ) * q ≤ Kc i)
    (hs : ∀ i < l, 0 ≤ s i ∧ s i ≤ q) (hm : ∀ i < l, 0 ≤ m i)
    (h1 : ∀ i < l, γ * G i ≤ P i + (Kc i - s i) * m i)
    (h2 : ∀ i < l, η * (P i + Po i) ≤ Fs (i + 1) - Fs i)
    (hd1 : ∀ i < l, (q - s i) * m i ≤ Po i) (hd2 : ∀ i < l, s i * m i ≤ P i)
    (hga : ∀ i < l, Φ + η * (1 - a) * ∑ j ∈ range i, Po j - Fs i ≤ G i)
    (hgb : ∀ i < l, γ * η * Φ + η * (1 - b) * ∑ j ∈ range i, Po j - Fs i ≤ G i) :
    jointY a b (γ * η) l l * Φ ≤ Fs l := by
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0; simp [jointY, hF0]
  obtain ⟨x, hx⟩ : ∃ x, x = γ * η := ⟨_, rfl⟩
  rw [← hx]
  have hgb' : ∀ i < l, x * Φ + η * (1 - b) * ∑ j ∈ range i, Po j - Fs i ≤ G i := by
    intro i hi; rw [hx]; exact hgb i hi
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg hγ.le hη
  have hx1 : x ≤ 1 := by rw [hx]; nlinarith
  have hlR : (0 : ℝ) < l := by exact_mod_cast hlpos
  obtain ⟨h, hh⟩ : ∃ h, h = x / l := ⟨_, rfl⟩
  have hhl : h * l = x := by rw [hh]; field_simp
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg hx0 hlR.le
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = jointY a b x l := ⟨_, rfl⟩
  rw [← hy]
  have hy0 : y 0 = 0 := by rw [hy]; rfl
  have hysucc : ∀ i, y (i + 1) = y i + h * max (1 - a * y i) (x - b * y i) := by
    intro i; rw [hy, hh]; rfl
  have hyb : ∀ i ≤ l, 0 ≤ y i ∧ y i ≤ x := by
    intro i hi
    obtain ⟨h0, h1'⟩ := jointY_bounds a b x l ha0 ha1 hb0 hx0 hx1 i hi
    rw [hy]
    refine ⟨h0, le_trans h1' ?_⟩
    have hil : (i : ℝ) ≤ l := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right hil (div_nonneg hx0 hlR.le)
    have e : (l : ℝ) * (x / l) = x := by field_simp
    linarith
  -- the step `d_j = h g(y_j)` lies in `[0, h]`
  have hdd : ∀ j < l, 0 ≤ y (j + 1) - y j ∧ y (j + 1) - y j ≤ h := by
    intro j hj
    obtain ⟨h0, h1'⟩ := hyb j hj.le
    have hay : a * y j ≤ y j := mul_le_of_le_one_left h0 ha1
    have hby : 0 ≤ b * y j := mul_nonneg hb0 h0
    have hay0 : 0 ≤ a * y j := mul_nonneg ha0 h0
    have g0 : 0 ≤ max (1 - a * y j) (x - b * y j) := le_trans (by linarith) (le_max_left _ _)
    have g1 : max (1 - a * y j) (x - b * y j) ≤ 1 := max_le (by linarith) (by linarith)
    rw [hysucc j]
    have e0 := mul_nonneg hh0 g0
    have e1 := mul_le_mul_of_nonneg_left g1 hh0
    constructor <;> linarith
  -- `Σ_{j<i} s_j = q l - K_i`
  have hssum : ∀ i ≤ l, ∑ j ∈ range i, s j = q * l - Kc i := by
    intro i
    induction i with
    | zero => intro _; simp [hK0]
    | succ i ih =>
      intro hi
      rw [sum_range_succ, ih (by omega), hK i (by omega)]; ring
  -- the quantities of Proof II
  obtain ⟨E, hE⟩ : ∃ E : ℕ → ℝ, ∀ i, E i = Fs i - y i * Φ := ⟨_, fun _ => rfl⟩
  obtain ⟨Ws, hWs⟩ : ∃ Ws : ℕ → ℝ, ∀ i, Ws i = ∑ j ∈ range i,
      ((q - s j) / q * ((y (j + 1) - y j) * Φ) - η * (q - s j) * m j) := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ, ∀ i, Z i = ∑ j ∈ range i, η * (q - s j) * m j :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℕ → ℝ, ∀ i, Θ i = ∑ j ∈ range i, s j / q * ((y (j + 1) - y j) * Φ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ PS : ℕ → ℝ, ∀ i, PS i = ∑ j ∈ range i, Po j := ⟨_, fun _ => rfl⟩
  have hWs_succ : ∀ i, Ws (i + 1)
      = Ws i + ((q - s i) / q * ((y (i + 1) - y i) * Φ) - η * (q - s i) * m i) := by
    intro i; rw [hWs, hWs, sum_range_succ]
  -- `Z_i - y_i F(O) = -Ws_i - Θ_i`
  have hZid : ∀ i, Z i - y i * Φ = -Ws i - Θ i := by
    intro i
    induction i with
    | zero => simp [hZ, hWs, hΘ, hy0]
    | succ i ih =>
      simp only [hZ, hWs, hΘ, sum_range_succ] at ih ⊢
      have key : (q - s i) / q + s i / q = 1 := by field_simp; ring
      linear_combination ih + ((y (i + 1) - y i) * Φ) * key
  -- `Z_i ≤ η Σ_{j<i} P^out_j`
  have hZPS : ∀ i ≤ l, Z i ≤ η * PS i := by
    intro i hi
    rw [hZ, hPS, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjl : j < l := by have := Finset.mem_range.mp hj; omega
    have := mul_le_mul_of_nonneg_left (hd1 j hjl) hη
    linarith
  -- `Θ_i ≤ (h F(O)/q)(q l - K_i)`
  have hΘle : ∀ i ≤ l, Θ i ≤ h * Φ / q * (q * l - Kc i) := by
    intro i hi
    rw [hΘ, ← hssum i hi, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro j hj
    have hjl : j < l := by have := Finset.mem_range.mp hj; omega
    obtain ⟨-, d1⟩ := hdd j hjl
    have hsq0 : 0 ≤ s j / q := div_nonneg (hs j hjl).1 hq.le
    have h3 : (y (j + 1) - y j) * Φ ≤ h * Φ := mul_le_mul_of_nonneg_right d1 hΦ
    have h4 := mul_le_mul_of_nonneg_left h3 hsq0
    have e : h * Φ / q * s j = s j / q * (h * Φ) := by ring
    linarith
  -- the invariant
  have inv : ∀ i ≤ l, 0 ≤ E i ∧
      ((l - i : ℕ) : ℝ) * q * max (E i) (E i + Ws i) ≤ Kc i * E i := by
    intro i
    induction i with
    | zero =>
      intro _
      have hE0 : E 0 = 0 := by rw [hE, hF0, hy0]; ring
      have hW0 : Ws 0 = 0 := by rw [hWs]; simp
      rw [hE0, hW0]; simp
    | succ i ih =>
      intro hi
      have hil : i < l := by omega
      obtain ⟨hEi, hinv⟩ := ih (by omega)
      obtain ⟨-, hsiq⟩ := hs i hil
      have hmi := hm i hil
      obtain ⟨hyi0, hyix⟩ := hyb i hil.le
      obtain ⟨M, hM⟩ : ∃ M, M = max (E i) (E i + Ws i) := ⟨_, rfl⟩
      rw [← hM] at hinv
      have hEM : E i ≤ M := hM ▸ le_max_left _ _
      have hWM : E i + Ws i ≤ M := hM ▸ le_max_right _ _
      have hM0 : 0 ≤ M := le_trans hEi hEM
      have hKr : ((l - i : ℕ) : ℝ) * q ≤ Kc i := hKl i hil.le
      have hr1 : (1 : ℝ) ≤ ((l - i : ℕ) : ℝ) := by
        have : 1 ≤ l - i := by omega
        exact_mod_cast this
      have hKle : Kc i ≤ q * l := by
        have := hssum i hil.le
        have h0 : 0 ≤ ∑ j ∈ range i, s j := Finset.sum_nonneg
          (fun j hj => (hs j (by have := Finset.mem_range.mp hj; omega)).1)
        linarith
      have hFs : Fs i = E i + y i * Φ := by rw [hE]; ring
      -- Proof I (2) with one pair `(τ, c)`, and `Σ θ_j d_j ≤ x(1 - K/k)`
      have pair : ∀ τ c : ℝ, 0 ≤ c → c ≤ 1 → (1 - c) * x ≤ τ - c * y i →
          τ * Φ + η * (1 - c) * PS i - Fs i ≤ G i →
          Kc i * ((τ - c * y i) * Φ) - q * l * M ≤ q * l * G i := by
        intro τ c hc0 hc1 hgc hG
        have hZc : (1 - c) * Z i ≤ η * (1 - c) * PS i := by
          have := mul_le_mul_of_nonneg_left (hZPS i hil.le) (show 0 ≤ 1 - c by linarith)
          linarith
        have hZeq : Z i = y i * Φ - Ws i - Θ i := by linarith [hZid i]
        have hcomb : c * E i + (1 - c) * (E i + Ws i) ≤ M := by
          have := mul_le_mul_of_nonneg_left hEM hc0
          have := mul_le_mul_of_nonneg_left hWM (show 0 ≤ 1 - c by linarith)
          linarith
        have e : (1 - c) * Z i = (1 - c) * (y i * Φ) - (1 - c) * Ws i - (1 - c) * Θ i := by
          rw [hZeq]; ring
        have s1 : (τ - c * y i) * Φ - M - (1 - c) * Θ i ≤ G i := by linarith
        have hql : 0 ≤ q * l := by positivity
        have s2 := mul_le_mul_of_nonneg_left s1 hql
        have hΘc : (1 - c) * Θ i ≤ (1 - c) * (h * Φ / q * (q * l - Kc i)) :=
          mul_le_mul_of_nonneg_left (hΘle i hil.le) (by linarith)
        have s3 := mul_le_mul_of_nonneg_left hΘc hql
        have e2 : q * l * ((1 - c) * (h * Φ / q * (q * l - Kc i)))
            = (1 - c) * x * (Φ * (q * l - Kc i)) := by
          rw [← hhl]; field_simp
        have hτ : (1 - c) * x * (Φ * (q * l - Kc i)) ≤ (τ - c * y i) * (Φ * (q * l - Kc i)) :=
          mul_le_mul_of_nonneg_right hgc (mul_nonneg hΦ (by linarith))
        linarith
      -- `k G_i ≥ K_i g_i F(O) - k M`
      obtain ⟨g, hg⟩ : ∃ g, g = max (1 - a * y i) (x - b * y i) := ⟨_, rfl⟩
      have hstar : Kc i * (g * Φ) - q * l * M ≤ q * l * G i := by
        rcases le_total (1 - a * y i) (x - b * y i) with hle | hle
        · rw [hg, max_eq_right hle]
          apply pair x b hb0 hb1
          · have := mul_le_mul_of_nonneg_left hyix hb0; linarith
          · rw [hPS i]; exact hgb' i hil
        · rw [hg, max_eq_left hle]
          apply pair 1 a ha0 ha1
          · have := mul_le_mul_of_nonneg_left hyix ha0; linarith
          · rw [hPS i, one_mul]; exact hga i hil
      -- Proof I (1): `x G_i ≤ R_i + η(K_i - q) m_i`
      have hstar2 : x * G i ≤ (Fs (i + 1) - Fs i) + η * (Kc i - q) * m i := by
        have e1 := mul_le_mul_of_nonneg_left (h1 i hil) hη
        have e2 := h2 i hil
        have e3 := mul_le_mul_of_nonneg_left (hd1 i hil) hη
        rw [hx]; linarith
      obtain ⟨R, hR⟩ : ∃ R, R = Fs (i + 1) - Fs i := ⟨_, rfl⟩
      rw [← hR] at hstar2
      obtain ⟨z, hz⟩ : ∃ z, z = R - h * g * Φ := ⟨_, rfl⟩
      obtain ⟨e, he⟩ : ∃ e, e = R - η * q * m i := ⟨_, rfl⟩
      have hyi1 : y (i + 1) = y i + h * g := by rw [hysucc i, hg]
      -- (3): `K z ≥ -q M + (K - q) e`
      have hzineq : -(q * M) + (Kc i - q) * e ≤ Kc i * z := by
        have t1 := mul_le_mul_of_nonneg_left hstar hh0
        have t2 := mul_le_mul_of_nonneg_left hstar2 hq.le
        have hxM : q * (x * M) ≤ q * M :=
          mul_le_mul_of_nonneg_left (mul_le_of_le_one_left hM0 hx1) hq.le
        have e4 : h * (q * l * G i) = q * (x * G i) := by rw [← hhl]; ring
        have e5 : h * (q * l * M) = q * (x * M) := by rw [← hhl]; ring
        rw [hz, he]
        linarith
      -- `e_i ≥ 0`
      have he0 : 0 ≤ e := by
        have e1 := h2 i hil
        have e2 := mul_le_mul_of_nonneg_left (hd1 i hil) hη
        have e3 := mul_le_mul_of_nonneg_left (hd2 i hil) hη
        rw [he, hR]; linarith
      have step := joint_step q (Kc i) ((l - i : ℕ) : ℝ) (s i) (E i) (E i + Ws i) e z hq hr1 hKr
        hsiq hEi (by rw [← hM]; exact hinv) he0 (by rw [← hM]; exact hzineq)
      have hE1 : E (i + 1) = E i + z := by
        rw [hE (i + 1), hE i, hz, hR, hyi1]; ring
      have hW1 : E (i + 1) + Ws (i + 1)
          = E i + Ws i + s i / q * z + (1 - s i / q) * e := by
        rw [hE1, hWs_succ, hyi1, hz, he]
        field_simp
        ring
      have hr' : ((l - (i + 1) : ℕ) : ℝ) = ((l - i : ℕ) : ℝ) - 1 := by
        rw [show l - i = l - (i + 1) + 1 by omega]; push_cast; ring
      obtain ⟨hA, hB⟩ := step
      refine ⟨by rw [hE1]; exact hA, ?_⟩
      rw [hW1, hE1, hK i hil, hr']
      exact hB
  obtain ⟨hEl, -⟩ := inv l le_rfl
  rw [hE] at hEl
  linarith

/-! ### Theorem 3 for runs -/

/-- **Theorem 3, the joint bound, along the run.** Let `0 < γ ≤ 1`, `α ≤ 1`, `1 - α ≤ η ≤ 1` and
`0 ≤ β ≤ 1`, and put `x = γη` and `a = 1 - (1-α)/η`. Under the run inequalities (a) to (e),
every run of batch greedy secures `F(A_l) ≥ y_l F(O)` with `y_0 = 0` and
`y_{i+1} = y_i + (x/l) max{1 - a y_i, x - β y_i}`, for every set `O` of `k = q l` items. -/
theorem joint_bound_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvStart F Q (q * l + q - 1) l α) (hinv : RunInvCurvStart F Q l β)
    (hηempty : RunSuperadd F Q (q * l) l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    jointY (1 - (1 - α) / η) β (γ * η) l l * F O ≤ F (runA Q l) := by
  obtain ⟨ha0, ha1, ha⟩ := credit_a_facts α η hα1 hαη
  have hη : 0 ≤ η := by linarith
  have hQne : ∀ i < l, (Q i).Nonempty := fun i hi => by
    rw [← Finset.card_pos, hQcard i hi]; exact hq
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have B := fun i hi => round_basic_run F Q O q l γ η hq hγ hF0 hmono hγrat hηrat hQcard hQdisj
    hgreedy hO i hi
  exact joint_scalar (1 - (1 - α) / η) β γ η (q : ℝ) (F O) l (fun i => F (runA Q i))
    (fun i => F (runA Q i ∪ O) - F (runA Q i)) (Pin F Q O) (Pout F Q O) (mm F Q)
    (fun i => (sn Q O i : ℝ)) (fun i => (Kn Q O i : ℝ)) ha0 ha1 hβ0 hβ1 hγ hγ1 hη hη1
    (by exact_mod_cast hq) hFO (by simp [runA, hF0])
    (by simp only [Kn, runA, Finset.sdiff_empty]; rw [hO]; push_cast; ring)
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
    (fun i _ => mm_nonneg F Q hmono i)
    (fun i hi => gap_upper_run F Q O q l γ hγrat hQdisj hgreedy hQne hO i hi)
    (fun i hi => (B i hi).1) (fun i hi => (B i hi).2.1) (fun i hi => (B i hi).2.2)
    (fun i hi => by
      have := curvature_step_credit_run F Q O q l α hcurv hQcard hQdisj (le_of_eq hO) i hi.le
      unfold PoutSum at this
      rw [ha]; linarith)
    (fun i hi => by
      have := superadd_step_credit_run F Q O q l γ η β hη hF0 hγrat hηempty hinv hQdisj
        (le_of_eq hO) i hi
      unfold PoutSum at this
      linarith)

/-- **Theorem 3, the joint bound**, from the parameters of the whole function: Definition 1 for
all disjoint `S` and `T`, Definition 2 for all disjoint `S` and `T`, and Definitions 3 and 4. -/
theorem joint_bound (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγall : ∀ S T, Disjoint S T → γ * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j)
    (hηall : SupermodRatioAll F η)
    (hcurv : ∀ S U j, S ⊆ U → j ∉ U → (1 - α) * gain F S j ≤ gain F U j)
    (hinv : ∀ S U j, S ⊆ U → j ∉ U → (1 - β) * gain F U j ≤ gain F S j)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l) :
    jointY (1 - (1 - α) / η) β (γ * η) l l * F O ≤ F (runA Q l) :=
  joint_bound_run F Q O q l γ η α β hq hγ hγ1 hη1 hα1 hαη hβ0 hβ1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ (fun S T h _ => hγall S T h))
    (fun i hi => hηall (runA Q i) (Q i) (hQdisj i hi).symm)
    (runCurvStart_of F Q _ l α hcurv) (runInvCurvStart_of F Q l β hinv hQdisj)
    (runSuperadd_of F Q (q * l) l η (fun T => hηall ∅ T (Finset.disjoint_empty_left T)))
    hQcard hQdisj hgreedy hO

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
