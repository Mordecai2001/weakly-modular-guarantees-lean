import WeaklyModularCurvature.Credit
import WeaklyModularCurvature.Classes

/-! # Theorem 5: the exact worst case from the two curvatures, for every schedule of batch sizes

A run adds batches of sizes `q 0, …, q (l-1) ≥ 1` with `k = Σ_i q i`. The set function is monotone
with `F ∅ = 0` and satisfies, for all `S ⊆ U` and `j ∉ U`,

* (A) `ρ_j(U) ≥ (1-α) ρ_j(S)`, the curvature, which is `WeaklyDRSupermodular F (1-α)`,
* (B) `ρ_j(S) ≥ (1-β) ρ_j(U)`, the inverse curvature, which is `WeaklyDRSubmodular F (1-β)`.

The rounds are numbered from `0`, so round `i` here is round `i+1` of the paper proof. -/

noncomputable section

open Finset

namespace WeaklyModularCurvature.Schedule

/-! ## Statement-level definitions -/

/-- `γ = k(1-β)/(k-β)`. -/
def gam (β : ℝ) (k : ℕ) : ℝ := k * (1 - β) / (k - β)

/-- `(γ/k) Σ_{i<l} (1-αγ/k)^i (α + (1-α) q_i)`, with `0^0 = 1`. -/
def value (α γ : ℝ) (k : ℕ) (q : ℕ → ℕ) (l : ℕ) : ℝ :=
  γ / k * ∑ i ∈ range l, (1 - α * γ / k) ^ i * (α + (1 - α) * q i)

/-- The bound `G(q_0, …, q_{l-1})` of Theorem 5. -/
def G (α β : ℝ) (k : ℕ) (q : ℕ → ℕ) (l : ℕ) : ℝ := value α (gam β k) k q l

/-- `Q 0, …, Q (l-1)` is a run of batch greedy with sizes `q 0, …, q (l-1)`: batch `i` has `q i`
items outside `A_i = Q 0 ∪ … ∪ Q (i-1)`, and no item outside `A_i ∪ Q i` has a larger gain at `A_i`
than an item of `Q i`. This covers every rule for breaking ties. -/
structure IsRun {V : Type*} [DecidableEq V] (F : Finset V → ℝ) (Q : ℕ → Finset V) (q : ℕ → ℕ)
    (l : ℕ) : Prop where
  card : ∀ i < l, (Q i).card = q i
  disj : ∀ i < l, Disjoint (Q i) (runA Q i)
  greedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
    gain F (runA Q i) b ≤ gain F (runA Q i) a

/-- Condition (A) with factor `b`, required only for sets `U` of at most `n` items. -/
def SupermodularUpTo {V : Type*} [DecidableEq V] (F : Finset V → ℝ) (b : ℝ) (n : ℕ) : Prop :=
  ∀ S U j, S ⊆ U → j ∉ U → U.card ≤ n → b * gain F S j ≤ gain F U j

/-- Condition (B) with factor `a`, required only for sets `U` of at most `n` items. -/
def SubmodularUpTo {V : Type*} [DecidableEq V] (F : Finset V → ℝ) (a : ℝ) (n : ℕ) : Prop :=
  ∀ S U j, S ⊆ U → j ∉ U → U.card ≤ n → a * gain F U j ≤ gain F S j

/-! ## Real inequalities -/

/-- Lemma F.1, proved with Bernoulli's inequality instead of derivatives. -/
lemma power_shift {x L s : ℝ} (hx0 : 0 ≤ x) (hx1 : x ≤ 1) (hL : 1 ≤ L) (hs : 1 ≤ s) (j : ℕ)
    (hj : (j : ℝ) + 1 ≤ L) :
    (1 - x / (L + s)) ^ (j + 1) ≤ (1 + x * (s - 1) / L) * (1 - x / L) ^ j := by
  have hLp : 0 < L := by linarith
  have hN : 0 < L + s := by linarith
  have hNx : 0 < L + s - x := by linarith
  obtain ⟨b, hb⟩ : ∃ b, b = 1 - x / (L + s) := ⟨_, rfl⟩
  obtain ⟨d, hd⟩ : ∃ d, d = x * s / (L * (L + s - x)) := ⟨_, rfl⟩
  have hbe : b = (L + s - x) / (L + s) := by rw [hb]; field_simp
  have hb0 : 0 < b := by rw [hbe]; positivity
  have hd0 : 0 ≤ d := by
    rw [hd]; exact div_nonneg (mul_nonneg hx0 (by linarith)) (mul_pos hLp hNx).le
  have ha : 1 - x / L = b * (1 - d) := by rw [hbe, hd]; field_simp; ring
  have ha0 : 0 ≤ 1 - x / L := by
    rw [sub_nonneg, div_le_one hLp]; linarith
  have hd1 : 0 ≤ 1 - d := by
    rw [ha] at ha0; exact nonneg_of_mul_nonneg_right ha0 hb0
  have hc0 : 0 ≤ 1 + x * (s - 1) / L := by
    have : 0 ≤ x * (s - 1) / L := div_nonneg (mul_nonneg hx0 (by linarith)) hLp.le
    linarith
  have bern : 1 - (L - 1) * d ≤ (1 - d) ^ j := by
    have h := one_add_mul_le_pow (show (-2 : ℝ) ≤ -d by linarith) j
    have h2 : (j : ℝ) * d ≤ (L - 1) * d := mul_le_mul_of_nonneg_right (by linarith) hd0
    have h3 : (1 + -d) = 1 - d := by ring
    rw [h3] at h
    linarith
  have key : b ≤ (1 + x * (s - 1) / L) * (1 - (L - 1) * d) := by
    have e : (1 + x * (s - 1) / L) * (1 - (L - 1) * d)
        = ((L + x * (s - 1)) * (L * (L + s - x) - (L - 1) * (x * s)))
          / (L * (L * (L + s - x))) := by
      rw [hd]; field_simp
    rw [e, hbe, div_le_div_iff₀ hN (by positivity)]
    have hB : 0 ≤ (L + s) * ((L - 1) * s ^ 2 + s - L) + L ^ 2 := by
      have h1 : 0 ≤ (L - 1) * s ^ 2 + s - L := by
        have h2 : 0 ≤ (L - 1) * (s ^ 2 - 1) :=
          mul_nonneg (by linarith) (by nlinarith)
        linarith
      positivity
    have hC : 0 ≤ L * s ^ 2 + s ^ 2 * (s - 1) := by
      have : 0 ≤ s ^ 2 * (s - 1) := mul_nonneg (sq_nonneg s) (by linarith)
      positivity
    have h1 := mul_nonneg hx0 (add_nonneg hC (mul_nonneg (sub_nonneg.mpr hx1) hB))
    linarith
  rw [← hb, ha, mul_pow, pow_succ]
  calc b ^ j * b ≤ b ^ j * ((1 + x * (s - 1) / L) * (1 - (L - 1) * d)) :=
        mul_le_mul_of_nonneg_left key (pow_nonneg hb0.le j)
    _ ≤ b ^ j * ((1 + x * (s - 1) / L) * (1 - d) ^ j) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left bern hc0) (pow_nonneg hb0.le j)
    _ = _ := by ring

/-- The potential `φ_i(K)` of Step 4. -/
def pot (α γ : ℝ) (q : ℕ → ℕ) (l i K : ℕ) : ℝ :=
  γ / K * ∑ r ∈ range (l - i), (1 - α * γ / K) ^ r * (α + (1 - α) * q (i + r))

/-- `n_i`, the number of items chosen from round `i` on. -/
def tail (q : ℕ → ℕ) (l i : ℕ) : ℕ := ∑ r ∈ range (l - i), q (i + r)

lemma pot_zero (α γ : ℝ) (k : ℕ) (q : ℕ → ℕ) (l : ℕ) : pot α γ q l 0 k = value α γ k q l := by
  simp [pot, value]

lemma pot_last (α γ : ℝ) (q : ℕ → ℕ) (l K : ℕ) : pot α γ q l l K = 0 := by simp [pot]

lemma tail_succ {q : ℕ → ℕ} {l i : ℕ} (hi : i < l) : tail q l i = q i + tail q l (i + 1) := by
  unfold tail
  obtain ⟨m, hm⟩ : ∃ m, l - i = m + 1 := ⟨l - i - 1, by omega⟩
  rw [hm, show l - (i + 1) = m by omega, sum_range_succ', add_comm]
  simp only [add_zero]
  congr 1
  exact sum_congr rfl fun r _ => by rw [show i + (r + 1) = i + 1 + r by ring]

lemma pot_succ (α γ : ℝ) {q : ℕ → ℕ} {l i : ℕ} (hi : i < l) (K : ℕ) :
    pot α γ q l i K
      = γ / K * (α + (1 - α) * q i) + (1 - α * γ / K) * pot α γ q l (i + 1) K := by
  unfold pot
  obtain ⟨m, hm⟩ : ∃ m, l - i = m + 1 := ⟨l - i - 1, by omega⟩
  rw [hm, show l - (i + 1) = m by omega, sum_range_succ', mul_add, add_comm]
  congr 1
  · simp
  · rw [mul_left_comm, mul_sum (range m) _ (1 - α * γ / K)]
    congr 1
    refine sum_congr rfl fun r _ => ?_
    rw [show i + (r + 1) = i + 1 + r by ring, pow_succ]
    ring

lemma len_le_tail {q : ℕ → ℕ} {l : ℕ} (hq : ∀ i < l, 1 ≤ q i) (i : ℕ) : l - i ≤ tail q l i := by
  unfold tail
  calc l - i = ∑ _r ∈ range (l - i), 1 := by simp
    _ ≤ _ := sum_le_sum fun r hr => hq (i + r) (by have := mem_range.mp hr; omega)

lemma base_bounds {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1) {K : ℕ}
    (hK : 1 ≤ K) : 0 ≤ 1 - α * γ / K ∧ 1 - α * γ / K ≤ 1 := by
  have hK' : (1 : ℝ) ≤ K := by exact_mod_cast hK
  have h1 : α * γ ≤ 1 := (mul_le_of_le_one_left hγ.le hα1).trans hγ1
  have h0 : 0 ≤ α * γ / K := div_nonneg (mul_nonneg hα0 hγ.le) (by linarith)
  have h2 : α * γ / K ≤ 1 := by rw [div_le_one (by linarith)]; linarith
  constructor <;> linarith

/-- The left half of (1). -/
lemma pot_nonneg {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (q : ℕ → ℕ) (l i K : ℕ) : 0 ≤ pot α γ q l i K := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp [pot]
  · have hb := (base_bounds hα0 hα1 hγ hγ1 h).1
    refine mul_nonneg (div_nonneg hγ.le (Nat.cast_nonneg K)) (sum_nonneg fun r _ => ?_)
    exact mul_nonneg (pow_nonneg hb r)
      (add_nonneg hα0 (mul_nonneg (by linarith) (Nat.cast_nonneg _)))

/-- The right half of (1), multiplied by `K`. -/
lemma pot_mul_le {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {q : ℕ → ℕ} {l : ℕ} (hq : ∀ i < l, 1 ≤ q i) (i K : ℕ) :
    (K : ℝ) * pot α γ q l i K ≤ tail q l i := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp
  have hKp : (0 : ℝ) < K := by exact_mod_cast h
  obtain ⟨hb0, hb1⟩ := base_bounds hα0 hα1 hγ hγ1 h
  have hterm : ∀ r ∈ range (l - i),
      (1 - α * γ / K) ^ r * (α + (1 - α) * q (i + r)) ≤ (q (i + r) : ℝ) := by
    intro r hr
    have hq1 : (1 : ℝ) ≤ q (i + r) := by
      exact_mod_cast hq (i + r) (by have := mem_range.mp hr; omega)
    have hv0 : 0 ≤ α + (1 - α) * (q (i + r) : ℝ) :=
      add_nonneg hα0 (mul_nonneg (by linarith) (by linarith))
    have hv1 : α + (1 - α) * (q (i + r) : ℝ) ≤ q (i + r) := by
      have := mul_le_mul_of_nonneg_left hq1 hα0
      linarith
    exact (mul_le_of_le_one_left hv0 (pow_le_one₀ hb0 hb1)).trans hv1
  have hs := sum_le_sum hterm
  have hs0 : (0 : ℝ) ≤ ∑ r ∈ range (l - i), (q (i + r) : ℝ) :=
    sum_nonneg fun _ _ => Nat.cast_nonneg _
  have e : (K : ℝ) * pot α γ q l i K
      = γ * ∑ r ∈ range (l - i), (1 - α * γ / K) ^ r * (α + (1 - α) * q (i + r)) := by
    unfold pot; field_simp
  rw [e]
  unfold tail
  push_cast
  exact (mul_le_mul_of_nonneg_left hs hγ.le).trans (mul_le_of_le_one_left hs0 hγ1)

lemma pot_le_one {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    {q : ℕ → ℕ} {l : ℕ} (hq : ∀ i < l, 1 ≤ q i) {i K : ℕ} (hK : tail q l i ≤ K) :
    pot α γ q l i K ≤ 1 := by
  rcases Nat.eq_zero_or_pos K with h | h
  · subst h; simp [pot]
  have hKp : (0 : ℝ) < K := by exact_mod_cast h
  have h1 := pot_mul_le hα0 hα1 hγ hγ1 hq i K
  have h2 : (tail q l i : ℝ) ≤ K := by exact_mod_cast hK
  have h3 : (K : ℝ) * pot α γ q l i K ≤ K * 1 := by linarith
  exact le_of_mul_le_mul_left h3 hKp

/-- Lemma F.2. The index `i` here is `i+1` in the paper proof. -/
lemma pot_shift {α γ : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (q : ℕ → ℕ) (l i L s : ℕ) (hL : l - i ≤ L) :
    (((L + s : ℕ) : ℝ) / γ - α) * pot α γ q l i (L + s)
      ≤ (((L + s : ℕ) : ℝ) / γ - α - (1 - α) * s) * pot α γ q l i L := by
  rcases Nat.eq_zero_or_pos s with h | hs
  · subst h; simp
  rcases Nat.eq_zero_or_pos L with h | hLp
  · subst h
    have : l - i = 0 := by omega
    simp [pot, this]
  have hs1 : (1 : ℝ) ≤ s := by exact_mod_cast hs
  have hL1 : (1 : ℝ) ≤ L := by exact_mod_cast hLp
  have hL0 : (0 : ℝ) < L := by linarith
  have hN : (0 : ℝ) < (L : ℝ) + s := by linarith
  have hx0 : 0 ≤ α * γ := mul_nonneg hα0 hγ.le
  have hx1 : α * γ ≤ 1 := (mul_le_of_le_one_left hγ.le hα1).trans hγ1
  unfold pot
  push_cast
  rw [← mul_assoc, ← mul_assoc]
  have e1 : (((L : ℝ) + s) / γ - α) * (γ / ((L : ℝ) + s)) = 1 - α * γ / ((L : ℝ) + s) := by
    field_simp
  have e2 : (((L : ℝ) + s) / γ - α - (1 - α) * s) * (γ / L)
      = 1 + (α * γ) * (s - 1) / L + s * (1 - γ) / L := by
    field_simp; ring
  rw [e1, e2, mul_sum, mul_sum]
  refine sum_le_sum fun j hj => ?_
  have hjL : (j : ℝ) + 1 ≤ L := by
    have := mem_range.mp hj
    exact_mod_cast (show j + 1 ≤ L by omega)
  have hv : 0 ≤ α + (1 - α) * (q (i + j) : ℝ) :=
    add_nonneg hα0 (mul_nonneg (by linarith) (Nat.cast_nonneg _))
  have h3 := power_shift hx0 hx1 hL1 hs1 j hjL
  have hp : 0 ≤ (1 - α * γ / L) ^ j :=
    pow_nonneg (base_bounds hα0 hα1 hγ hγ1 hLp).1 j
  have hextra : 0 ≤ (s : ℝ) * (1 - γ) / L * (1 - α * γ / L) ^ j :=
    mul_nonneg (div_nonneg (mul_nonneg (by linarith) (by linarith)) hL0.le) hp
  rw [← mul_assoc, ← mul_assoc]
  refine mul_le_mul_of_nonneg_right ?_ hv
  rw [pow_succ] at h3
  linarith

/-- One step of the backward induction, over plain reals. Here `n'` is `n_{i+1}`,
`P` is `Π_i`, `W` is `Ω_i`, and `rest` is the value collected after round `i`. -/
lemma step_real {α γ K q s n' m M P W R D rest φ ψ φ' : ℝ}
    (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hK : 0 < K)
    (hs0 : 0 ≤ s) (hsq : s ≤ q) (hKn : q + n' ≤ K)
    (hψ1 : ψ ≤ 1) (hψn : (K - s) * ψ ≤ n')
    (hφ : φ = γ / K * (α + (1 - α) * q) + (1 - α * γ / K) * φ')
    (hshift : (K / γ - α) * φ' ≤ (K / γ - α - (1 - α) * s) * ψ)
    (hR : α * M + (1 - α) * (P + W) ≤ R)
    (hW : (q - s) * m ≤ W) (hm : 0 ≤ m) (hP : s * m ≤ P) (hmM : m ≤ M) (hPM : P ≤ s * M)
    (hD : γ * D ≤ P + (K - s) * m) (hD0 : 0 ≤ D)
    (hrest : (D - R + (1 - α) * W) * ψ ≤ rest) :
    D * φ ≤ R + rest := by
  have hl0 : 0 ≤ 1 - α := by linarith
  have hψ' : 0 ≤ 1 - ψ := by linarith
  -- the value collected from round `i` on
  have hbase : D * ψ + (1 - ψ) * (α * M + (1 - α) * P) + (1 - α) * W ≤ R + rest := by
    have h := mul_le_mul_of_nonneg_left hR hψ'
    linarith
  have hM0 : 0 ≤ M := hm.trans hmM
  have hP0 : 0 ≤ P := (mul_nonneg hs0 hm).trans hP
  have hW0 : 0 ≤ W := (mul_nonneg (sub_nonneg.mpr hsq) hm).trans hW
  have hAP : 0 ≤ α * M + (1 - α) * P := add_nonneg (mul_nonneg hα0 hM0) (mul_nonneg hl0 hP0)
  rcases le_or_gt φ ψ with hle | hlt
  · have h1 := mul_le_mul_of_nonneg_left hle hD0
    have h2 := mul_nonneg hψ' hAP
    have h3 := mul_nonneg hl0 hW0
    linarith
  · have hδ : 0 < φ - ψ := sub_pos.mpr hlt
    -- inequality (4)
    have h4 : K / γ * (φ - ψ) ≤ (1 - ψ) * (α + (1 - α) * s) + (1 - α) * (q - s) := by
      have e : K / γ * φ = α + (1 - α) * q + (K / γ - α) * φ' := by
        rw [hφ]; field_simp
      rw [mul_sub, e]
      linarith
    -- the upper bound on the gap
    have hDγ : D ≤ (P + (K - s) * m) / γ := by rw [le_div_iff₀ hγ]; linarith
    have hgap : (φ - ψ) * D ≤ (φ - ψ) * ((P + (K - s) * m) / γ) :=
      mul_le_mul_of_nonneg_left hDγ hδ.le
    suffices hmain : (φ - ψ) * ((P + (K - s) * m) / γ)
        ≤ (1 - ψ) * (α * M + (1 - α) * P) + (1 - α) * W by linarith
    have h4m := mul_le_mul_of_nonneg_right h4 hm
    have hWl := mul_le_mul_of_nonneg_left hW hl0
    rcases hs0.eq_or_lt with hs | hs
    · -- no item of `O` in the batch
      subst hs
      have hP00 : P = 0 := le_antisymm (by simpa using hPM) hP0
      subst hP00
      have h5 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hmM hα0) hψ'
      have e : (φ - ψ) * ((0 + (K - 0) * m) / γ) = K / γ * (φ - ψ) * m := by ring
      rw [e]
      linarith
    · -- inequality (5)
      have h5 : s / γ * (φ - ψ) ≤ (1 - ψ) * (α + (1 - α) * s) := by
        have h6 : s * (K / γ * (φ - ψ))
            ≤ s * ((1 - ψ) * (α + (1 - α) * s) + (1 - α) * (q - s)) :=
          mul_le_mul_of_nonneg_left h4 hs.le
        have h7 : q - s ≤ (K - s) * (1 - ψ) := by linarith
        have h8 : (q - s) * ((1 - α) * s) ≤ (K - s) * (1 - ψ) * (α + (1 - α) * s) := by
          have h9 : 0 ≤ (1 - α) * s := mul_nonneg hl0 hs.le
          exact mul_le_mul h7 (by linarith) h9 ((sub_nonneg.mpr hsq).trans h7)
        have h10 : K * (s / γ * (φ - ψ)) ≤ K * ((1 - ψ) * (α + (1 - α) * s)) := by
          have e : K * (s / γ * (φ - ψ)) = s * (K / γ * (φ - ψ)) := by ring
          rw [e]
          linarith
        exact le_of_mul_le_mul_left h10 hK
      have hh0 : 0 ≤ P - s * m := sub_nonneg.mpr hP
      have h5h := mul_le_mul_of_nonneg_right h5 hh0
      have hsM := mul_le_mul_of_nonneg_left hPM (mul_nonneg hψ' hα0)
      have h4s := mul_le_mul_of_nonneg_left h4m hs.le
      have hWs := mul_le_mul_of_nonneg_left hWl hs.le
      refine le_of_mul_le_mul_left ?_ hs
      have e : s * ((φ - ψ) * ((P + (K - s) * m) / γ))
          = s * (K / γ * (φ - ψ) * m) + s / γ * (φ - ψ) * (P - s * m) := by ring
      rw [e]
      linarith

/-! ## The guarantee -/

section Bound

variable {V : Type*} [DecidableEq V]

lemma gam_bounds {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1) {k : ℕ} (hk : 1 ≤ k) :
    0 < gam β k ∧ gam β k ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - β := by linarith
  refine ⟨div_pos (mul_pos (by linarith) (by linarith)) h1, ?_⟩
  unfold gam
  rw [div_le_one h1]
  have := mul_le_mul_of_nonneg_right hk' hβ0
  linarith

/-- (B) gives the submodularity ratio `γ = k(1-β)/(k-β)` for sets of at most `k` items.
Only sets `U` of fewer than `|S| + |T|` items are used. -/
theorem ratio_of_inverse_curvature (F : Finset V → ℝ) {β : ℝ} (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hmono : ∀ S T, S ⊆ T → F S ≤ F T) (n k : ℕ) (hB : SubmodularUpTo F (1 - β) n)
    (S T : Finset V) (hST : Disjoint S T) (hT : T.card ≤ k) (hn : S.card + T.card ≤ n + 1) :
    gam β k * (F (S ∪ T) - F S) ≤ ∑ j ∈ T, gain F S j := by
  rcases T.eq_empty_or_nonempty with h | hne
  · subst h; simp
  have hcard : 1 ≤ T.card := hne.card_pos
  -- one choice of the first item
  have one : ∀ t ∈ T, (1 - β) * (F (S ∪ T) - F S)
      ≤ (1 - β) * gain F S t + (∑ j ∈ T, gain F S j - gain F S t) := by
    intro t ht
    have h := chain_sum_le (fun A => -((1 - β) * F A)) (insert t S) (fun j => -gain F S j)
      (T.erase t) (fun T' hT' j hj hjT' => by
        have hjT := mem_of_mem_erase hj
        have hjS : j ∉ S := disjoint_right.mp hST hjT
        have hjt : j ≠ t := ne_of_mem_erase hj
        have hjU : j ∉ insert t S ∪ T' := by simp [hjS, hjt, hjT']
        have hsub : insert j (insert t S ∪ T') ⊆ S ∪ T := by
          intro x hx
          simp only [mem_insert, mem_union] at hx ⊢
          rcases hx with rfl | (rfl | hx) | hx
          · exact Or.inr hjT
          · exact Or.inr ht
          · exact Or.inl hx
          · exact Or.inr (mem_of_mem_erase (hT' hx))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem hjU, card_union_of_disjoint hST] at hc
        have := hB S (insert t S ∪ T') j
          ((subset_insert _ _).trans subset_union_left) hjU (by omega)
        unfold gain at this ⊢
        linarith)
    have e : insert t S ∪ T.erase t = S ∪ T := by
      ext x
      simp only [mem_union, mem_insert, mem_erase]
      by_cases hx : x = t
      · subst hx; simp [ht]
      · simp [hx]
    rw [e, sum_neg_distrib] at h
    rw [← sum_erase_add T (gain F S) ht]
    unfold gain at h ⊢
    linarith
  -- the average over the first item
  have avg := sum_le_sum one
  rw [sum_add_distrib, sum_sub_distrib, ← mul_sum T (gain F S)] at avg
  simp only [sum_const, nsmul_eq_mul] at avg
  have hρ : 0 ≤ F (S ∪ T) - F S := sub_nonneg.mpr (hmono _ _ subset_union_left)
  obtain ⟨ρ, hρe⟩ : ∃ ρ, ρ = F (S ∪ T) - F S := ⟨_, rfl⟩
  obtain ⟨P, hPe⟩ : ∃ P, P = ∑ j ∈ T, gain F S j := ⟨_, rfl⟩
  rw [← hρe] at avg hρ ⊢
  rw [← hPe] at avg ⊢
  have hK1 : (1 : ℝ) ≤ T.card := by exact_mod_cast hcard
  have hKk : (T.card : ℝ) ≤ k := by exact_mod_cast hT
  obtain ⟨K, hKe⟩ : ∃ K : ℝ, K = T.card := ⟨_, rfl⟩
  rw [← hKe] at avg hK1 hKk
  have hkβ : 0 < (k : ℝ) - β := by linarith
  have hKβ : 0 < K - β := by linarith
  unfold gam
  rw [div_mul_eq_mul_div, div_le_iff₀ hkβ]
  have h1 : (k - β) * (K * ((1 - β) * ρ)) ≤ (k - β) * ((K - β) * P) :=
    mul_le_mul_of_nonneg_left (by linarith) hkβ.le
  have h2 : 0 ≤ β * (k - K) * ((1 - β) * ρ) :=
    mul_nonneg (mul_nonneg hβ0 (by linarith)) (mul_nonneg (by linarith) hρ)
  refine le_of_mul_le_mul_left ?_ hKβ
  linarith

variable {F : Finset V → ℝ} {Q : ℕ → Finset V} {q : ℕ → ℕ} {l : ℕ}

lemma card_run (h : IsRun F Q q l) : ∀ i ≤ l, (runA Q i).card = ∑ r ∈ range i, q r := by
  intro i
  induction i with
  | zero => intro _; simp [runA]
  | succ i ih =>
    intro hi
    rw [runA_succ, card_union_of_disjoint (h.disj i (by omega)).symm, ih (by omega),
      h.card i (by omega), sum_range_succ]

lemma sum_split {i : ℕ} (hi : i ≤ l) : ∑ r ∈ range i, q r + tail q l i = ∑ r ∈ range l, q r := by
  unfold tail
  rw [← sum_range_add, Nat.add_sub_cancel' hi]

lemma run_mono (Q : ℕ → Finset V) {i j : ℕ} (hij : i ≤ j) : runA Q i ⊆ runA Q j := by
  induction j, hij using Nat.le_induction with
  | base => exact Subset.refl _
  | succ j _ ih => exact ih.trans subset_union_left

/-- Step 2: a batch gains at least `α ρ_a + (1-α) Σ_{t ∈ Q_i} ρ_t` for each of its items `a`. -/
lemma batch_gain {α : ℝ} {n : ℕ} (hA : SupermodularUpTo F (1 - α) n) {i : ℕ}
    (hdisj : Disjoint (Q i) (runA Q i)) (hn : (runA Q (i + 1)).card ≤ n + 1) {a : V}
    (ha : a ∈ Q i) :
    α * gain F (runA Q i) a + (1 - α) * ∑ t ∈ Q i, gain F (runA Q i) t
      ≤ F (runA Q (i + 1)) - F (runA Q i) := by
  have h := chain_sum_le F (insert a (runA Q i)) (fun t => (1 - α) * gain F (runA Q i) t)
    ((Q i).erase a) (fun T' hT' t ht htT' => by
      have htQ := mem_of_mem_erase ht
      have htA : t ∉ runA Q i := disjoint_left.mp hdisj htQ
      have hta : t ≠ a := ne_of_mem_erase ht
      have htU : t ∉ insert a (runA Q i) ∪ T' := by simp [htA, hta, htT']
      have hsub : insert t (insert a (runA Q i) ∪ T') ⊆ runA Q (i + 1) := by
        intro x hx
        simp only [runA_succ, mem_insert, mem_union] at hx ⊢
        rcases hx with rfl | (rfl | hx) | hx
        · exact Or.inr htQ
        · exact Or.inr ha
        · exact Or.inl hx
        · exact Or.inr (mem_of_mem_erase (hT' hx))
      have hc := card_le_card hsub
      rw [card_insert_of_notMem htU] at hc
      exact hA _ _ t ((subset_insert _ _).trans subset_union_left) htU (by omega))
  have e : insert a (runA Q i) ∪ (Q i).erase a = runA Q (i + 1) := by
    rw [runA_succ]
    ext x
    simp only [mem_union, mem_insert, mem_erase]
    by_cases hx : x = a
    · subst hx; simp [ha]
    · simp [hx]
  rw [e, ← mul_sum] at h
  rw [← sum_erase_add _ _ ha]
  unfold gain at h ⊢
  linarith

/-- `F(A_i ∪ O) ≥ F(O) + (1-α) Σ_{j<i} Ω_j`. -/
lemma union_gain {α : ℝ} {n : ℕ} (hA : SupermodularUpTo F (1 - α) n) (O : Finset V)
    (hdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) (hn : (runA Q l).card + O.card ≤ n + 1) :
    ∀ i ≤ l, F O + (1 - α) * PoutSum F Q O i ≤ F (runA Q i ∪ O) := by
  intro i
  induction i with
  | zero => intro _; simp [PoutSum, runA]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have h := chain_sum_le F (runA Q i ∪ O) (fun t => (1 - α) * gain F (runA Q i) t) (Q i \ O)
      (fun T' hT' t ht htT' => by
        have htQ : t ∈ Q i := (mem_sdiff.mp ht).1
        have htO : t ∉ O := (mem_sdiff.mp ht).2
        have htA : t ∉ runA Q i := disjoint_left.mp (hdisj i (by omega)) htQ
        have htU : t ∉ runA Q i ∪ O ∪ T' := by simp [htA, htO, htT']
        have hstep : runA Q (i + 1) ⊆ runA Q l := run_mono Q hi
        have hsub : insert t (runA Q i ∪ O ∪ T') ⊆ runA Q l ∪ O := by
          intro x hx
          simp only [mem_insert, mem_union] at hx ⊢
          rcases hx with rfl | (hx | hx) | hx
          · exact Or.inl (hstep (by rw [runA_succ]; exact mem_union_right _ htQ))
          · exact Or.inl (hstep (by rw [runA_succ]; exact mem_union_left _ hx))
          · exact Or.inr hx
          · exact Or.inl (hstep (by
              rw [runA_succ]; exact mem_union_right _ (mem_sdiff.mp (hT' hx)).1))
        have hc := card_le_card hsub
        rw [card_insert_of_notMem htU] at hc
        have hc2 := card_union_le (runA Q l) O
        exact hA _ _ t (subset_union_left.trans subset_union_left) htU (by omega))
    have e : runA Q i ∪ O ∪ Q i \ O = runA Q (i + 1) ∪ O := by
      rw [runA_succ]
      ext x; simp only [mem_union, mem_sdiff]; tauto
    rw [e, ← mul_sum] at h
    rw [PoutSum_succ, mul_add]
    unfold Pout
    linarith

/-- The backward induction over the rounds, for a comparison set of exactly `k` items.
The gap is `D_i = F(O) + (1-α) Σ_{j<i} Ω_j - F(A_i)`. -/
lemma backward {α γ : ℝ} {k : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hmono : ∀ S T, S ⊆ T → F S ≤ F T) (hrun : IsRun F Q q l) (hq : ∀ i < l, 1 ≤ q i)
    (hk : ∑ i ∈ range l, q i = k) (hA : SupermodularUpTo F (1 - α) (2 * k - 1))
    (hratio : RunSubmodRatio F Q k l γ) (O : Finset V) (hO : O.card = k) :
    ∀ d i, i + d = l →
      (F O + (1 - α) * PoutSum F Q O i - F (runA Q i)) * pot α γ q l i (Kn Q O i)
        ≤ F (runA Q l) - F (runA Q i) := by
  have hcardl : (runA Q l).card = k := by rw [card_run hrun l le_rfl, hk]
  have hKn : ∀ i ≤ l, tail q l i ≤ Kn Q O i := by
    intro i hi
    have h1 := le_card_sdiff (runA Q i) O
    rw [card_run hrun i hi, hO] at h1
    have h2 := sum_split (q := q) hi
    unfold Kn
    omega
  intro d
  induction d with
  | zero =>
    intro i hi
    obtain rfl : i = l := by omega
    rw [pot_last]; simp
  | succ d ih =>
    intro i hi
    have hil : i < l := by omega
    have ih' := ih (i + 1) (by omega)
    obtain ⟨D, hDe⟩ : ∃ D, D = F O + (1 - α) * PoutSum F Q O i - F (runA Q i) := ⟨_, rfl⟩
    rw [← hDe]
    have hpot0 := pot_nonneg hα0 hα1 hγ hγ1 q l i (Kn Q O i)
    rcases le_or_gt D 0 with hneg | hpos
    · have h1 : D * pot α γ q l i (Kn Q O i) ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hneg hpot0
      have h2 := hmono _ _ (run_mono Q hil.le)
      linarith
    have hdisj := hrun.disj i hil
    have hqi := hq i hil
    have hne : (Q i).Nonempty := by rw [← card_pos, hrun.card i hil]; omega
    have hKs := Kn_succ Q O i hdisj
    have htail := tail_succ (q := q) hil
    have hKi := hKn i hil.le
    have hKi1 := hKn (i + 1) hil
    have hk1 : 1 ≤ k := by
      have : Kn Q O i ≤ k := by rw [← hO]; exact card_le_card sdiff_subset
      omega
    have hsq : sn Q O i ≤ q i := by
      rw [← hrun.card i hil]; exact card_le_card inter_subset_left
    have hKR : (Kn Q O i : ℝ) = Kn Q O (i + 1) + sn Q O i := by exact_mod_cast hKs
    have hcardi : (runA Q (i + 1)).card ≤ k := by
      rw [← hcardl]; exact card_le_card (run_mono Q hil)
    -- the item of largest gain in the batch
    obtain ⟨a, haQ, hamax⟩ := exists_max_image (Q i) (gain F (runA Q i)) hne
    have hR := batch_gain hA hdisj (by omega) haQ
    have hsplit : ∑ t ∈ Q i, gain F (runA Q i) t = Pin F Q O i + Pout F Q O i := by
      unfold Pin Pout; exact (sum_inter_add_sum_sdiff _ _ _).symm
    rw [hsplit] at hR
    -- the bound on the gap
    have hU := union_gain hA O hrun.disj (by omega) i hil.le
    have hrat := hratio i hil (O \ runA Q i) disjoint_sdiff
      (by rw [← hO]; exact card_le_card sdiff_subset)
    rw [union_sdiff_self_eq_union] at hrat
    have hgs := greedy_sum F Q O i hdisj (hrun.greedy i hil) hne
    have hDb : γ * D ≤ Pin F Q O i + ((Kn Q O i : ℝ) - sn Q O i) * mm F Q i := by
      have h1 : γ * D ≤ γ * (F (runA Q i ∪ O) - F (runA Q i)) :=
        mul_le_mul_of_nonneg_left (by linarith) hγ.le
      rw [hKR, add_sub_cancel_right]
      linarith
    have hWb : ((q i : ℝ) - sn Q O i) * mm F Q i ≤ Pout F Q O i := by
      have h := card_nsmul_le_sum (Q i \ O) (gain F (runA Q i)) (mm F Q i)
        (fun b hb => mm_le F Q i b (sdiff_subset hb))
      rw [nsmul_eq_mul] at h
      have hcd := card_sdiff_add_card_inter (Q i) O
      rw [hrun.card i hil] at hcd
      have hcast : ((Q i \ O).card : ℝ) = (q i : ℝ) - sn Q O i := by
        unfold sn; rw [← hcd]; push_cast; ring
      rw [hcast] at h
      exact h
    have hPb : (sn Q O i : ℝ) * mm F Q i ≤ Pin F Q O i := by
      have h := card_nsmul_le_sum (Q i ∩ O) (gain F (runA Q i)) (mm F Q i)
        (fun b hb => mm_le F Q i b (inter_subset_left hb))
      rw [nsmul_eq_mul] at h
      exact h
    have hPM : Pin F Q O i ≤ (sn Q O i : ℝ) * gain F (runA Q i) a := by
      have h := sum_le_card_nsmul (Q i ∩ O) (gain F (runA Q i)) (gain F (runA Q i) a)
        (fun b hb => hamax b (inter_subset_left hb))
      rw [nsmul_eq_mul] at h
      exact h
    -- the claim for the next round
    have hrest : (D - (F (runA Q (i + 1)) - F (runA Q i)) + (1 - α) * Pout F Q O i)
        * pot α γ q l (i + 1) (Kn Q O (i + 1)) ≤ F (runA Q l) - F (runA Q (i + 1)) := by
      refine le_trans (le_of_eq ?_) ih'
      rw [PoutSum_succ, hDe]; ring
    have hlen := len_le_tail hq (i + 1)
    have hsh := pot_shift hα0 hα1 hγ hγ1 q l (i + 1) (Kn Q O (i + 1)) (sn Q O i) (by omega)
    rw [← hKs] at hsh
    have hψn := pot_mul_le hα0 hα1 hγ hγ1 hq (i + 1) (Kn Q O (i + 1))
    have hstep := step_real (K := (Kn Q O i : ℝ)) (q := (q i : ℝ)) (s := (sn Q O i : ℝ))
      (n' := (tail q l (i + 1) : ℝ)) (m := mm F Q i) (M := gain F (runA Q i) a)
      (P := Pin F Q O i) (W := Pout F Q O i) (R := F (runA Q (i + 1)) - F (runA Q i)) (D := D)
      hα0 hα1 hγ (by exact_mod_cast (show 0 < Kn Q O i by omega)) (Nat.cast_nonneg _)
      (by exact_mod_cast hsq) (by exact_mod_cast (show q i + tail q l (i + 1) ≤ Kn Q O i by omega))
      (pot_le_one hα0 hα1 hγ hγ1 hq hKi1)
      (by rw [hKR, add_sub_cancel_right]; exact hψn)
      (pot_succ α γ hil (Kn Q O i)) hsh hR hWb (mm_nonneg F Q hmono i) hPb
      (mm_le F Q i a haQ) hPM hDb hpos.le hrest
    linarith

/-- **Theorem 5 from a ratio that holds along the run.** Let `F` be monotone with `F ∅ = 0` and let
(A) hold for sets `U` of at most `2k-1` items. If the run satisfies `γ₀ ρ_T(A_i) ≤ Σ_{t ∈ T}
ρ_t(A_i)` for every round `i` and every `T` of at most `k` items outside `A_i`, with `0 < γ₀ ≤ 1`,
then the final set has at least `(γ₀/k) Σ_{i<l} (1-αγ₀/k)^i (α + (1-α) q_i)` times the value of
every set of at most `k` items. -/
theorem schedule_bound_of_ratio {α γ₀ : ℝ} {k : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hγ : 0 < γ₀)
    (hγ1 : γ₀ ≤ 1) (hF : NormalizedMonotone F) (hrun : IsRun F Q q l) (hq : ∀ i < l, 1 ≤ q i)
    (hk : ∑ i ∈ range l, q i = k) (hA : SupermodularUpTo F (1 - α) (2 * k - 1))
    (hratio : RunSubmodRatio F Q k l γ₀) (O : Finset V) (hO : O.card ≤ k) :
    value α γ₀ k q l * F O ≤ F (runA Q l) := by
  have hcardl : (runA Q l).card = k := by rw [card_run hrun l le_rfl, hk]
  obtain ⟨O', hOO', -, hO'⟩ := exists_subsuperset_card_eq
    (subset_union_left (s₁ := O) (s₂ := runA Q l)) hO
    (by rw [← hcardl]; exact card_le_card subset_union_right)
  have h := backward hα0 hα1 hγ hγ1 hF.2 hrun hq hk hA hratio O' hO' l 0 (by omega)
  have hK0 : Kn Q O' 0 = k := by simp [Kn, runA, hO']
  have hA0 : F (runA Q 0) = 0 := hF.1
  have hP0 : PoutSum F Q O' 0 = 0 := by simp [PoutSum]
  rw [hK0, hA0, hP0, pot_zero] at h
  have hv : 0 ≤ value α γ₀ k q l := by
    rw [← pot_zero]; exact pot_nonneg hα0 hα1 hγ hγ1 q l 0 k
  have h2 := mul_le_mul_of_nonneg_left (hF.2 _ _ hOO') hv
  linarith

/-- **Theorem 5, the bound, with the sets that its proof uses.** The bound of
`schedule_bound` needs (A) and (B) only for sets `U` of at most `2k-1` items. -/
theorem schedule_bound_local {α β : ℝ} {k : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β)
    (hβ1 : β < 1) (hF : NormalizedMonotone F) (hA : SupermodularUpTo F (1 - α) (2 * k - 1))
    (hB : SubmodularUpTo F (1 - β) (2 * k - 1)) (hrun : IsRun F Q q l) (hq : ∀ i < l, 1 ≤ q i)
    (hk : ∑ i ∈ range l, q i = k) (O : Finset V) (hO : O.card ≤ k) :
    G α β k q l * F O ≤ F (runA Q l) := by
  rcases Nat.eq_zero_or_pos l with h | hl
  · subst h
    simp [G, value, runA, hF.1]
  have hk1 : 1 ≤ k := by
    have := single_le_sum (f := q) (fun i _ => Nat.zero_le _) (mem_range.mpr hl)
    have := hq 0 hl
    omega
  obtain ⟨hγ, hγ1⟩ := gam_bounds hβ0 hβ1 hk1
  refine schedule_bound_of_ratio hα0 hα1 hγ hγ1 hF hrun hq hk hA ?_ O hO
  intro i hi T hT hTc
  refine ratio_of_inverse_curvature F hβ0 hβ1 hF.2 (2 * k - 1) k hB _ T hT hTc ?_
  have h1 := card_run hrun i hi.le
  have h2 := sum_split (q := q) hi.le
  omega

/-- **Theorem 5, the bound.** Let `F` be monotone with `F ∅ = 0`, let `0 ≤ α ≤ 1` and `0 ≤ β < 1`,
and suppose `ρ_j(U) ≥ (1-α) ρ_j(S)` and `ρ_j(S) ≥ (1-β) ρ_j(U)` whenever `S ⊆ U` and `j ∉ U`. Take
any run of batch greedy with batch sizes `q_0, …, q_{l-1} ≥ 1` that sum to `k`, with any rule for
breaking ties. Then its final set has at least `G(q_0, …, q_{l-1})` times the value of every set of
at most `k` items, where `G = (γ/k) Σ_{i<l} (1-αγ/k)^i (α + (1-α) q_i)` and `γ = k(1-β)/(k-β)`. -/
theorem schedule_bound {α β : ℝ} {k : ℕ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (hF : NormalizedMonotone F) (hA : WeaklyDRSupermodular F (1 - α))
    (hB : WeaklyDRSubmodular F (1 - β)) (hrun : IsRun F Q q l) (hq : ∀ i < l, 1 ≤ q i)
    (hk : ∑ i ∈ range l, q i = k) (O : Finset V) (hO : O.card ≤ k) :
    G α β k q l * F O ≤ F (runA Q l) :=
  schedule_bound_local hα0 hα1 hβ0 hβ1 hF (fun S U j h1 h2 _ => hA S U j h1 h2)
    (fun S U j h1 h2 _ => hB S U j h1 h2) hrun hq hk O hO

end Bound

/-! ## An instance that attains the bound

The items carry labels `0, …, l`. The items with label `i < l` form batch `i` and the items with
label `l` form the comparison set `O`. -/

section Attain

variable {V : Type*}

/-- The number of items of `S` with label `j`. -/
def num (lab : V → ℕ) (S : Finset V) (j : ℕ) : ℕ := #{v ∈ S | lab v = j}

/-- `1` for a positive number and `0` for zero. -/
def occ (m : ℕ) : ℝ := if m = 0 then 0 else 1

/-- The function `H` of the proof: `H(0) = 0` and `H(t) = (t-β)/(k-β)` for `t ≥ 1`. The second
formula equals `γ/k + (t-1)(1-γ/k)/(k-1)` for `k ≥ 2`. -/
def height (β : ℝ) (k t : ℕ) : ℝ := if t = 0 then 0 else (t - β) / (k - β)

/-- The weight of block `j`, `w_j = (γ/k) z^j` with `γ/k = (1-β)/(k-β)`. -/
def weight (α β : ℝ) (k j : ℕ) : ℝ :=
  (1 - β) / (k - β) * (1 - α * ((1 - β) / (k - β))) ^ j

/-- `Σ_{j : e_j ≥ 1} w_j`, so the function `C` of the proof is `α` times this sum. -/
def cover (α β : ℝ) (k l : ℕ) (lab : V → ℕ) (S : Finset V) : ℝ :=
  ∑ j ∈ range l, weight α β k j * occ (num lab S j)

/-- `W = Σ_j w_j e_j`. -/
def load (α β : ℝ) (k l : ℕ) (lab : V → ℕ) (S : Finset V) : ℝ :=
  ∑ j ∈ range l, weight α β k j * num lab S j

/-- The attaining function `F = E + (1-C) H(t)` with `E = C + (1-α) W`. -/
def attain (α β : ℝ) (k l : ℕ) (lab : V → ℕ) (S : Finset V) : ℝ :=
  α * cover α β k l lab S + (1 - α) * load α β k l lab S
    + (1 - α * cover α β k l lab S) * height β k (num lab S l)

lemma occ_bounds (m : ℕ) : 0 ≤ occ m ∧ occ m ≤ 1 ∧ occ m ≤ m := by
  unfold occ
  split_ifs with h
  · simp
  · exact ⟨zero_le_one, le_rfl, by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h⟩

lemma occ_mono {m n : ℕ} (h : m ≤ n) : occ m ≤ occ n := by
  unfold occ
  split_ifs <;> first | omega | norm_num

lemma num_mono (lab : V → ℕ) {S U : Finset V} (h : S ⊆ U) (j : ℕ) : num lab S j ≤ num lab U j :=
  card_le_card (filter_subset_filter _ h)

lemma num_insert [DecidableEq V] (lab : V → ℕ) {S : Finset V} {v : V} (hv : v ∉ S) (j : ℕ) :
    num lab (insert v S) j = num lab S j + if lab v = j then 1 else 0 := by
  unfold num
  rw [filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp [hv])]
  · simp

section Facts

variable {α β : ℝ} {k l : ℕ}

lemma first_bounds (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) :
    0 < (1 - β) / (k - β) ∧ (k : ℝ) * ((1 - β) / (k - β)) ≤ 1 ∧ (1 - β) / (k - β) ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - β := by linarith
  have h2 : 0 < 1 - β := by linarith
  refine ⟨div_pos h2 h1, ?_, by rw [div_le_one h1]; linarith⟩
  rw [← mul_div_assoc, div_le_one h1]
  have := mul_le_mul_of_nonneg_right hk' hβ0
  linarith

lemma decay_bounds (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) :
    0 ≤ 1 - α * ((1 - β) / (k - β)) ∧ 1 - α * ((1 - β) / (k - β)) ≤ 1 := by
  obtain ⟨h1, -, h2⟩ := first_bounds hβ0 hβ1 hk
  have h3 := mul_nonneg hα0 h1.le
  have h4 : α * ((1 - β) / (k - β)) ≤ 1 := (mul_le_of_le_one_left h1.le hα1).trans h2
  constructor <;> linarith

lemma weight_bounds (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) (j : ℕ) :
    0 ≤ weight α β k j ∧ weight α β k j ≤ (1 - β) / (k - β) := by
  obtain ⟨h1, -, -⟩ := first_bounds hβ0 hβ1 hk
  obtain ⟨h2, h3⟩ := decay_bounds hα0 hα1 hβ0 hβ1 hk
  exact ⟨mul_nonneg h1.le (pow_nonneg h2 j), mul_le_of_le_one_right h1.le (pow_le_one₀ h2 h3)⟩

lemma weight_anti (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) {i j : ℕ}
    (hij : i ≤ j) : weight α β k j ≤ weight α β k i := by
  obtain ⟨h1, -, -⟩ := first_bounds hβ0 hβ1 hk
  obtain ⟨h2, h3⟩ := decay_bounds hα0 hα1 hβ0 hβ1 hk
  exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one h2 h3 hij) h1.le

/-- `C = 1 - z^i` when exactly the first `i` blocks are hit. -/
lemma weight_sum (α β : ℝ) (k i : ℕ) :
    α * ∑ j ∈ range i, weight α β k j = 1 - (1 - α * ((1 - β) / (k - β))) ^ i := by
  have h := geom_sum_mul (1 - α * ((1 - β) / (k - β))) i
  unfold weight
  rw [← mul_sum]
  linarith

lemma cover_bounds (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k)
    (hlk : l ≤ k) (lab : V → ℕ) (S : Finset V) :
    0 ≤ cover α β k l lab S ∧ cover α β k l lab S ≤ 1 := by
  have hw := weight_bounds hα0 hα1 hβ0 hβ1 hk
  refine ⟨sum_nonneg fun j _ => mul_nonneg (hw j).1 (occ_bounds _).1, ?_⟩
  obtain ⟨h1, h2, -⟩ := first_bounds hβ0 hβ1 hk
  have h3 : cover α β k l lab S ≤ ∑ _j ∈ range l, (1 - β) / (k - β) :=
    sum_le_sum fun j _ => (mul_le_of_le_one_right (hw j).1 (occ_bounds _).2.1).trans (hw j).2
  rw [sum_const, card_range, nsmul_eq_mul] at h3
  have h4 : (l : ℝ) * ((1 - β) / (k - β)) ≤ k * ((1 - β) / (k - β)) :=
    mul_le_mul_of_nonneg_right (by exact_mod_cast hlk) h1.le
  linarith

lemma cover_mono (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k)
    (lab : V → ℕ) {S U : Finset V} (h : S ⊆ U) :
    cover α β k l lab S ≤ cover α β k l lab U :=
  sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (occ_mono (num_mono lab h j))
    (weight_bounds hα0 hα1 hβ0 hβ1 hk j).1

lemma height_zero (β : ℝ) (k : ℕ) : height β k 0 = 0 := by simp [height]

lemma height_bounds (hβ1 : β < 1) (hk : 1 ≤ k) {t : ℕ} (ht : t ≤ k) :
    0 ≤ height β k t ∧ height β k t ≤ 1 := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - β := by linarith
  unfold height
  split_ifs with h
  · simp
  · have ht1 : (1 : ℝ) ≤ t := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr h
    have ht2 : (t : ℝ) ≤ k := by exact_mod_cast ht
    exact ⟨div_nonneg (by linarith) h1.le, by rw [div_le_one h1]; linarith⟩

/-- The increments of `H` are `(1-β)/(k-β)` and then `1/(k-β)`. -/
lemma height_step (β : ℝ) (k t : ℕ) :
    height β k (t + 1) - height β k t = if t = 0 then (1 - β) / (k - β) else 1 / (k - β) := by
  unfold height
  rcases Nat.eq_zero_or_pos t with h | h
  · subst h; simp
  · have h' : t ≠ 0 := by omega
    simp only [Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte, h']
    push_cast
    ring

lemma height_step_facts (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) {s t : ℕ} (hst : s ≤ t) :
    0 ≤ height β k (s + 1) - height β k s ∧
    height β k (s + 1) - height β k s ≤ height β k (t + 1) - height β k t ∧
    (1 - β) * (height β k (t + 1) - height β k t) ≤ height β k (s + 1) - height β k s := by
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have h1 : 0 < (k : ℝ) - β := by linarith
  have e : (1 - β) / ((k : ℝ) - β) = (1 - β) * (1 / (k - β)) := by ring
  have h2 : 0 < 1 / ((k : ℝ) - β) := by positivity
  have h3 : 0 < (1 - β) * (1 / ((k : ℝ) - β)) := mul_pos (by linarith) h2
  have h4 : (1 - β) * (1 / ((k : ℝ) - β)) ≤ 1 / (k - β) :=
    mul_le_of_le_one_left h2.le (by linarith)
  have h5 : (1 - β) * ((1 - β) * (1 / ((k : ℝ) - β))) ≤ (1 - β) * (1 / (k - β)) :=
    mul_le_of_le_one_left h3.le (by linarith)
  rw [height_step, height_step, e]
  split_ifs with ha hb hb
  · exact ⟨h3.le, le_rfl, h5⟩
  · exact ⟨h3.le, h4, le_rfl⟩
  · omega
  · exact ⟨h2.le, le_rfl, h4⟩

lemma height_mono (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) {s t : ℕ} (hst : s ≤ t) :
    height β k s ≤ height β k t := by
  induction t, hst using Nat.le_induction with
  | base => exact le_rfl
  | succ t _ ih => linarith [(height_step_facts hβ0 hβ1 hk (le_refl t)).1]

section Gains

variable [DecidableEq V] {lab : V → ℕ}

/-- The gain of an item of `O`. -/
lemma gain_top {S : Finset V} {v : V} (hv : v ∉ S) (h : lab v = l) :
    gain (attain α β k l lab) S v
      = (1 - α * cover α β k l lab S)
        * (height β k (num lab S l + 1) - height β k (num lab S l)) := by
  have e : ∀ j ∈ range l, num lab (insert v S) j = num lab S j := by
    intro j hj
    have : lab v ≠ j := by have := mem_range.mp hj; omega
    rw [num_insert lab hv, ite_eq_right this, add_zero]
  have hc : cover α β k l lab (insert v S) = cover α β k l lab S :=
    sum_congr rfl fun j hj => by rw [e j hj]
  have hw : load α β k l lab (insert v S) = load α β k l lab S :=
    sum_congr rfl fun j hj => by rw [e j hj]
  unfold gain attain
  rw [hc, hw, num_insert lab hv, ite_eq_left h]
  ring

/-- The gain of an item of block `j`: it is `w_j (1-αH)` for the first item of the block and
`(1-α) w_j` for a later one. -/
lemma gain_block {S : Finset V} {v : V} (hv : v ∉ S) (h : lab v < l) :
    gain (attain α β k l lab) S v
      = weight α β k (lab v)
        * ((1 - α) + α * (1 - occ (num lab S (lab v))) * (1 - height β k (num lab S l))) := by
  have hl : num lab (insert v S) l = num lab S l := by
    rw [num_insert lab hv, ite_eq_right (by omega), add_zero]
  have hc : cover α β k l lab (insert v S)
      = cover α β k l lab S + weight α β k (lab v) * (1 - occ (num lab S (lab v))) := by
    rw [← sub_eq_iff_eq_add']
    unfold cover
    rw [← sum_sub_distrib, sum_eq_single_of_mem (lab v) (mem_range.mpr h)]
    · rw [num_insert lab hv, ite_eq_left rfl,
        show occ (num lab S (lab v) + 1) = 1 by simp [occ]]
      ring
    · intro j _ hj
      rw [num_insert lab hv, ite_eq_right (Ne.symm hj), add_zero, sub_self]
  have hw : load α β k l lab (insert v S) = load α β k l lab S + weight α β k (lab v) := by
    rw [← sub_eq_iff_eq_add']
    unfold load
    rw [← sum_sub_distrib, sum_eq_single_of_mem (lab v) (mem_range.mpr h)]
    · rw [num_insert lab hv, ite_eq_left rfl]
      push_cast; ring
    · intro j _ hj
      rw [num_insert lab hv, ite_eq_right (Ne.symm hj), add_zero, sub_self]
  unfold gain attain
  rw [hc, hw, hl]
  ring

omit [DecidableEq V] in
/-- The bracket in `gain_block` lies in `[1-α, 1]` and does not increase with the set. -/
lemma bracket_facts (hα0 : 0 ≤ α) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k)
    (htop : ∀ S, num lab S l ≤ k) {S U : Finset V} (hSU : S ⊆ U) (j : ℕ) :
    1 - α ≤ (1 - α) + α * (1 - occ (num lab S j)) * (1 - height β k (num lab S l)) ∧
    (1 - α) + α * (1 - occ (num lab S j)) * (1 - height β k (num lab S l)) ≤ 1 ∧
    (1 - α) + α * (1 - occ (num lab U j)) * (1 - height β k (num lab U l))
      ≤ (1 - α) + α * (1 - occ (num lab S j)) * (1 - height β k (num lab S l)) := by
  obtain ⟨o1, o2, -⟩ := occ_bounds (num lab S j)
  obtain ⟨-, u2, -⟩ := occ_bounds (num lab U j)
  obtain ⟨a1, a2⟩ := height_bounds hβ1 hk (htop S)
  obtain ⟨-, b2⟩ := height_bounds hβ1 hk (htop U)
  have o3 := occ_mono (num_mono lab hSU j)
  have h3 := height_mono hβ0 hβ1 hk (num_mono lab hSU l)
  have x0 : 0 ≤ α * (1 - occ (num lab S j)) := mul_nonneg hα0 (by linarith)
  have x1 : α * (1 - occ (num lab S j)) ≤ α := mul_le_of_le_one_right hα0 (by linarith)
  have x2 : α * (1 - occ (num lab U j)) ≤ α * (1 - occ (num lab S j)) :=
    mul_le_mul_of_nonneg_left (by linarith) hα0
  have y0 := mul_nonneg x0 (sub_nonneg.mpr a2)
  have y1 : α * (1 - occ (num lab S j)) * (1 - height β k (num lab S l)) ≤ α :=
    (mul_le_of_le_one_right x0 (by linarith)).trans x1
  have y2 := mul_le_mul x2 (show 1 - height β k (num lab U l) ≤ 1 - height β k (num lab S l) by
    linarith) (sub_nonneg.mpr b2) x0
  exact ⟨by linarith, by linarith, by linarith⟩

/-- (A) for the attaining function. -/
lemma attain_A (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) (hlk : l ≤ k)
    (hlab : ∀ v, lab v ≤ l) (htop : ∀ S, num lab S l ≤ k) :
    WeaklyDRSupermodular (attain α β k l lab) (1 - α) := by
  intro S U v hSU hvU
  have hvS : v ∉ S := fun h => hvU (hSU h)
  have hl0 : 0 ≤ 1 - α := by linarith
  rcases (hlab v).lt_or_eq with h | h
  · rw [gain_block hvS h, gain_block hvU h]
    obtain ⟨w0, -⟩ := weight_bounds hα0 hα1 hβ0 hβ1 hk (lab v)
    obtain ⟨-, a, -⟩ := bracket_facts hα0 hβ0 hβ1 hk htop hSU (lab v)
    obtain ⟨b, -, -⟩ := bracket_facts hα0 hβ0 hβ1 hk htop (Subset.refl U) (lab v)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left ((mul_le_of_le_one_right hl0 a).trans b) w0
  · rw [gain_top hvS h, gain_top hvU h, ← mul_assoc]
    obtain ⟨d0, d1, -⟩ := height_step_facts hβ0 hβ1 hk (num_mono lab hSU l)
    obtain ⟨c0, -⟩ := cover_bounds hα0 hα1 hβ0 hβ1 hk hlk lab S
    obtain ⟨-, c1⟩ := cover_bounds hα0 hα1 hβ0 hβ1 hk hlk lab U
    have h1 : (1 - α) * (1 - α * cover α β k l lab S) ≤ 1 - α :=
      mul_le_of_le_one_right hl0 (by linarith [mul_nonneg hα0 c0])
    have h2 : 1 - α ≤ 1 - α * cover α β k l lab U := by
      linarith [mul_le_of_le_one_right hα0 c1]
    exact mul_le_mul (h1.trans h2) d1 d0 (hl0.trans h2)

/-- (B) for the attaining function. -/
lemma attain_B (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k) (hlk : l ≤ k)
    (hlab : ∀ v, lab v ≤ l) (htop : ∀ S, num lab S l ≤ k) :
    WeaklyDRSubmodular (attain α β k l lab) (1 - β) := by
  intro S U v hSU hvU
  have hvS : v ∉ S := fun h => hvU (hSU h)
  rcases (hlab v).lt_or_eq with h | h
  · rw [gain_block hvS h, gain_block hvU h]
    obtain ⟨w0, -⟩ := weight_bounds hα0 hα1 hβ0 hβ1 hk (lab v)
    obtain ⟨-, -, a⟩ := bracket_facts hα0 hβ0 hβ1 hk htop hSU (lab v)
    obtain ⟨b, -, -⟩ := bracket_facts hα0 hβ0 hβ1 hk htop (Subset.refl U) (lab v)
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left
      ((mul_le_of_le_one_left (by linarith) (by linarith)).trans a) w0
  · rw [gain_top hvS h, gain_top hvU h, mul_left_comm]
    obtain ⟨d0, -, d2⟩ := height_step_facts hβ0 hβ1 hk (num_mono lab hSU l)
    obtain ⟨-, c1⟩ := cover_bounds hα0 hα1 hβ0 hβ1 hk hlk lab U
    have c2 := cover_mono (l := l) hα0 hα1 hβ0 hβ1 hk lab hSU
    have h1 : 1 - α * cover α β k l lab U ≤ 1 - α * cover α β k l lab S := by
      linarith [mul_le_mul_of_nonneg_left c2 hα0]
    have h2 : 0 ≤ 1 - α * cover α β k l lab U := by
      linarith [mul_le_of_le_one_right hα0 c1]
    exact (mul_le_mul_of_nonneg_left d2 h2).trans (mul_le_mul_of_nonneg_right h1 d0)

omit [DecidableEq V] in
lemma attain_mono (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k)
    (hlk : l ≤ k) (hlab : ∀ v, lab v ≤ l) (htop : ∀ S, num lab S l ≤ k) :
    NormalizedMonotone (attain α β k l lab) := by
  classical
  refine ⟨by simp [attain, cover, load, num, occ, height], fun S T hST => ?_⟩
  have h := chain_sum_le (attain α β k l lab) S (fun _ => 0) (T \ S) (fun T' _ v hv hvT' => by
    have hvU : v ∉ S ∪ T' := by simp [(mem_sdiff.mp hv).2, hvT']
    rcases (hlab v).lt_or_eq with h | h
    · rw [gain_block hvU h]
      obtain ⟨w0, -⟩ := weight_bounds hα0 hα1 hβ0 hβ1 hk (lab v)
      obtain ⟨b, -, -⟩ := bracket_facts hα0 hβ0 hβ1 hk htop (Subset.refl (S ∪ T')) (lab v)
      exact mul_nonneg w0 (by linarith)
    · rw [gain_top hvU h]
      obtain ⟨d0, -, -⟩ := height_step_facts hβ0 hβ1 hk (le_refl (num lab (S ∪ T') l))
      obtain ⟨-, c1⟩ := cover_bounds hα0 hα1 hβ0 hβ1 hk hlk lab (S ∪ T')
      exact mul_nonneg (by linarith [mul_le_of_le_one_right hα0 c1]) d0)
  rw [sum_const_zero, union_sdiff_of_subset hST] at h
  linarith

end Gains

/-- Every set of at most `k` items has value at most `1`. -/
lemma attain_le_one (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k)
    {lab : V → ℕ} (hlab : ∀ v, lab v ≤ l) (S : Finset V) (hS : S.card ≤ k) :
    attain α β k l lab S ≤ 1 := by
  have hw := weight_bounds (α := α) hα0 hα1 hβ0 hβ1 hk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hkβ : 0 < (k : ℝ) - β := by linarith
  have htot : ∑ j ∈ range l, num lab S j + num lab S l = S.card := by
    rw [← sum_range_succ]
    exact (card_eq_sum_card_fiberwise fun v _ => by
      simpa using Nat.lt_succ_of_le (hlab v)).symm
  have ht : num lab S l ≤ k := by omega
  obtain ⟨a0, a1⟩ := height_bounds hβ1 hk ht
  have hCW : cover α β k l lab S ≤ load α β k l lab S :=
    sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (occ_bounds _).2.2 (hw j).1
  have hW : load α β k l lab S ≤ (1 - β) / (k - β) * (k - num lab S l) := by
    have h1 : load α β k l lab S ≤ ∑ j ∈ range l, (1 - β) / (k - β) * (num lab S j : ℝ) :=
      sum_le_sum fun j _ => mul_le_mul_of_nonneg_right (hw j).2 (Nat.cast_nonneg _)
    rw [← mul_sum] at h1
    refine h1.trans (mul_le_mul_of_nonneg_left ?_ (first_bounds hβ0 hβ1 hk).1.le)
    have h2 : ((∑ j ∈ range l, num lab S j : ℕ) : ℝ) + num lab S l ≤ k := by
      exact_mod_cast htot.le.trans hS
    push_cast at h2
    linarith
  have hHW : height β k (num lab S l) + (1 - β) / (k - β) * (k - num lab S l) ≤ 1 := by
    have htk : (num lab S l : ℝ) ≤ k := by exact_mod_cast ht
    unfold height
    split_ifs with h
    · rw [h]
      have := (first_bounds hβ0 hβ1 hk).2.1
      push_cast
      linarith
    · rw [div_mul_eq_mul_div, ← add_div, div_le_one hkβ]
      linarith [mul_nonneg hβ0 (sub_nonneg.mpr htk)]
  have h1 := mul_le_mul_of_nonneg_left hCW (mul_nonneg hα0 (sub_nonneg.mpr a1))
  have hW0 : 0 ≤ load α β k l lab S :=
    sum_nonneg fun j _ => mul_nonneg (hw j).1 (Nat.cast_nonneg _)
  have h2 := mul_nonneg (mul_nonneg hα0 a0) hW0
  unfold attain
  linarith

section Labelled

variable [Fintype V] [DecidableEq V] {lab : V → ℕ} {q : ℕ → ℕ}

/-- The items with label `i`. -/
def block (lab : V → ℕ) (i : ℕ) : Finset V := {v | lab v = i}

omit [DecidableEq V] in
lemma mem_block {i : ℕ} {v : V} : v ∈ block lab i ↔ lab v = i := by simp [block]

lemma mem_runA_block {i : ℕ} {v : V} : v ∈ runA (block lab) i ↔ lab v < i := by
  induction i with
  | zero => simp [runA]
  | succ i ih => rw [runA_succ, mem_union, ih, mem_block]; omega

omit [DecidableEq V] in
lemma num_block (i j : ℕ) : num lab (block lab i) j = if i = j then (block lab i).card else 0 := by
  unfold num
  split_ifs with h
  · subst h
    rw [filter_true_of_mem fun v hv => mem_block.mp hv]
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv
    rw [mem_block.mp hv]; exact h

lemma num_runA (i j : ℕ) :
    num lab (runA (block lab) i) j = if j < i then (block lab j).card else 0 := by
  unfold num
  split_ifs with h
  · congr 1
    ext v
    rw [mem_filter, mem_runA_block, mem_block]
    constructor
    · exact fun h => h.2
    · exact fun hv => ⟨hv ▸ h, hv⟩
  · rw [card_eq_zero, filter_eq_empty_iff]
    intro v hv
    have := mem_runA_block.mp hv
    omega

/-- `C = 1 - z^i` before round `i`. -/
lemma cover_runA (hcard : ∀ i < l, (block lab i).card = q i) (hq : ∀ i < l, 1 ≤ q i) {i : ℕ}
    (hi : i ≤ l) :
    cover α β k l lab (runA (block lab) i) = ∑ j ∈ range i, weight α β k j := by
  unfold cover
  rw [← sum_subset (range_subset_range.mpr hi)]
  · refine sum_congr rfl fun j hj => ?_
    have hji := mem_range.mp hj
    have hne : (block lab j).card ≠ 0 := by
      rw [hcard j (by omega)]; have := hq j (by omega); omega
    rw [num_runA, ite_eq_left hji, occ, ite_eq_right hne, mul_one]
  · intro j _ hj
    rw [num_runA, ite_eq_right (by simpa using hj)]
    simp [occ]

/-- At the start of round `i` every available item gains at most `w_i`, and the items of block `i`
gain exactly `w_i`. -/
lemma gain_runA (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hk : 1 ≤ k)
    (hlab : ∀ v, lab v ≤ l) (hcard : ∀ i < l, (block lab i).card = q i) (hq : ∀ i < l, 1 ≤ q i)
    {i : ℕ} (hi : i < l) {v : V} (hv : i ≤ lab v) :
    gain (attain α β k l lab) (runA (block lab) i) v ≤ weight α β k i ∧
    (lab v = i → gain (attain α β k l lab) (runA (block lab) i) v = weight α β k i) := by
  have hvA : v ∉ runA (block lab) i := by rw [mem_runA_block]; omega
  have hl0 : num lab (runA (block lab) i) l = 0 := by rw [num_runA, ite_eq_right (by omega)]
  rcases (hlab v).lt_or_eq with h | h
  · have hv0 : num lab (runA (block lab) i) (lab v) = 0 := by
      rw [num_runA, ite_eq_right (by omega)]
    have e : gain (attain α β k l lab) (runA (block lab) i) v = weight α β k (lab v) := by
      rw [gain_block hvA h, hl0, hv0, height_zero]
      simp [occ]
    rw [e]
    exact ⟨weight_anti hα0 hα1 hβ0 hβ1 hk hv, fun h => by rw [h]⟩
  · have e : gain (attain α β k l lab) (runA (block lab) i) v = weight α β k i := by
      rw [gain_top hvA h, hl0, height_step, ite_eq_left rfl, cover_runA hcard hq hi.le,
        weight_sum]
      unfold weight; ring
    exact ⟨e.le, fun _ => e⟩

end Labelled

end Facts

/-- The ground set of the attaining instance: one block of `size j` items for every label
`j ≤ l`. -/
abbrev Item (l : ℕ) (size : ℕ → ℕ) : Type := (j : Fin (l + 1)) × Fin (size j)

/-- The label of an item. -/
def label {l : ℕ} {size : ℕ → ℕ} (v : Item l size) : ℕ := v.1

lemma card_label {l : ℕ} {size : ℕ → ℕ} {j : ℕ} (hj : j ≤ l) :
    (block (label (l := l) (size := size)) j).card = size j := by
  have e : block (label (l := l) (size := size)) j
      = univ.image (Sigma.mk (⟨j, Nat.lt_succ_of_le hj⟩ : Fin (l + 1))) := by
    ext ⟨a, b⟩
    simp only [mem_block, mem_image, mem_univ, true_and, label]
    constructor
    · rintro rfl
      exact ⟨b, rfl⟩
    · rintro ⟨x, hx⟩
      rw [← (Sigma.mk.inj_iff.mp hx).1]
  rw [e, card_image_of_injective _ sigma_mk_injective]
  simp

/-- **Theorem 5, attainment.** For all `0 ≤ α ≤ 1`, all `0 ≤ β < 1` and all batch sizes
`q_0, …, q_{l-1} ≥ 1` with `l ≥ 1` and sum `k`, there are a finite ground set, a monotone `F` with
`F ∅ = 0` that satisfies (A) with `α` and (B) with `β`, a run of batch greedy with these sizes, and
a set `O` of `k` items such that `F O = 1` is the largest value of a set of at most `k` items and
the run ends with the value `G(q_0, …, q_{l-1})`. Hence the factor of `schedule_bound` cannot be
improved. The constants are the best ones for this `F`: every `α'` for which (A) holds is at least
`α`, and for `k ≥ 2` every `β'` for which (B) holds is at least `β`. -/
theorem schedule_attained {α β : ℝ} (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1)
    (q : ℕ → ℕ) (k l : ℕ) (hl : 1 ≤ l) (hq : ∀ i < l, 1 ≤ q i) (hk : ∑ i ∈ range l, q i = k) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset V → ℝ) (Q : ℕ → Finset V)
      (O : Finset V),
      NormalizedMonotone F ∧ WeaklyDRSupermodular F (1 - α) ∧ WeaklyDRSubmodular F (1 - β) ∧
      IsRun F Q q l ∧ O.card = k ∧ F O = 1 ∧ (∀ S : Finset V, S.card ≤ k → F S ≤ F O) ∧
      F (runA Q l) = G α β k q l ∧
      (∀ α', WeaklyDRSupermodular F (1 - α') → α ≤ α') ∧
      (2 ≤ k → ∀ β', WeaklyDRSubmodular F (1 - β') → β ≤ β') := by
  have hlk : l ≤ k := by
    calc l = ∑ _i ∈ range l, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => hq i (mem_range.mp hi)
      _ = k := hk
  have hk1 : 1 ≤ k := hl.trans hlk
  have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  have hkβ : 0 < (k : ℝ) - β := by linarith
  have hp := (first_bounds hβ0 hβ1 hk1).1
  let size : ℕ → ℕ := fun j => if j < l then q j else k
  obtain ⟨lab, hlabe⟩ : ∃ lab : Item l size → ℕ, lab = label := ⟨_, rfl⟩
  have hlab : ∀ v, lab v ≤ l := by
    intro v; rw [hlabe]; exact Nat.le_of_lt_succ v.1.isLt
  have hcard : ∀ i < l, (block lab i).card = q i := by
    intro i hi
    rw [hlabe, card_label hi.le]
    exact ite_eq_left hi
  have hcardO : (block lab l).card = k := by
    rw [hlabe, card_label le_rfl]
    exact ite_eq_right (lt_irrefl l)
  have htop : ∀ S, num lab S l ≤ k := by
    intro S
    rw [← hcardO]
    exact card_le_card fun v hv => mem_block.mpr (mem_filter.mp hv).2
  have hcovO : cover α β k l lab (block lab l) = 0 := by
    refine sum_eq_zero fun j hj => ?_
    rw [num_block, ite_eq_right (by have := mem_range.mp hj; omega)]
    simp [occ]
  have hFO : attain α β k l lab (block lab l) = 1 := by
    have h1 : load α β k l lab (block lab l) = 0 := by
      refine sum_eq_zero fun j hj => ?_
      rw [num_block, ite_eq_right (by have := mem_range.mp hj; omega)]
      simp
    unfold attain
    rw [hcovO, h1, num_block, ite_eq_left rfl, hcardO, height, ite_eq_right (by omega),
      div_self hkβ.ne']
    ring
  have hA := attain_A hα0 hα1 hβ0 hβ1 hk1 hlk hlab htop
  have hB := attain_B hα0 hα1 hβ0 hβ1 hk1 hlk hlab htop
  have hzero : ∀ j, num lab ∅ j = 0 := fun j => by simp [num]
  have hcov0 : cover α β k l lab ∅ = 0 := by simp [cover, hzero, occ]
  refine ⟨Item l size, inferInstance, inferInstance, attain α β k l lab, block lab, block lab l,
    attain_mono hα0 hα1 hβ0 hβ1 hk1 hlk hlab htop, hA, hB, ⟨hcard, ?_, ?_⟩, hcardO, hFO, ?_, ?_,
    ?_, ?_⟩
  · -- the batches are disjoint from the earlier ones
    intro i _
    rw [disjoint_left]
    intro v hv hv'
    rw [mem_block] at hv
    rw [mem_runA_block] at hv'
    omega
  · -- greedy may choose the blocks
    intro i hi a ha b hb _
    rw [mem_block] at ha
    rw [mem_runA_block, not_lt] at hb
    rw [(gain_runA hα0 hα1 hβ0 hβ1 hk1 hlab hcard hq hi ha.ge).2 ha]
    exact (gain_runA hα0 hα1 hβ0 hβ1 hk1 hlab hcard hq hi hb).1
  · -- the optimum
    intro S hS
    rw [hFO]
    exact attain_le_one hα0 hα1 hβ0 hβ1 hk1 hlab S hS
  · -- the final value
    have h1 : load α β k l lab (runA (block lab) l) = ∑ j ∈ range l, weight α β k j * q j := by
      refine sum_congr rfl fun j hj => ?_
      have hjl := mem_range.mp hj
      rw [num_runA, ite_eq_left hjl, hcard j hjl]
    have h2 : gam β k / k = (1 - β) / (k - β) := by unfold gam; field_simp
    unfold attain G value
    rw [cover_runA hcard hq le_rfl, h1, num_runA, ite_eq_right (lt_irrefl l), height_zero,
      mul_zero, add_zero, mul_div_assoc, h2, mul_sum, mul_sum, mul_sum, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => ?_
    unfold weight; ring
  · -- the best constant in (A)
    intro α' h
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (block lab 0).card by
      rw [hcard 0 hl]; exact hq 0 hl)
    rw [mem_block] at hv
    have hvO : v ∉ block lab l := by rw [mem_block]; omega
    have h1 := h ∅ (block lab l) v (empty_subset _) hvO
    rw [gain_block (notMem_empty v) (by omega), gain_block hvO (by omega), hzero, hzero,
      num_block, num_block, ite_eq_left rfl, ite_eq_right (by omega), hcardO, height_zero, hv,
      height, ite_eq_right (by omega), div_self hkβ.ne'] at h1
    simp only [weight, occ, pow_zero, mul_one, ↓reduceIte, sub_zero, sub_self, mul_zero, add_zero,
      sub_add_cancel] at h1
    rw [mul_comm] at h1
    linarith [le_of_mul_le_mul_left h1 hp]
  · -- the best constant in (B)
    intro hk2 β' h
    obtain ⟨v, hv⟩ := card_pos.mp (show 0 < (block lab l).card by omega)
    have hv' := mem_block.mp hv
    have h1 := h ∅ ((block lab l).erase v) v (empty_subset _) (notMem_erase v _)
    have hn : num lab ((block lab l).erase v) l = k - 1 := by
      unfold num
      rw [filter_true_of_mem fun u hu => mem_block.mp (mem_of_mem_erase hu),
        card_erase_of_mem hv, hcardO]
    have hc : cover α β k l lab ((block lab l).erase v) = 0 := by
      refine le_antisymm ?_ (cover_bounds hα0 hα1 hβ0 hβ1 hk1 hlk lab _).1
      rw [← hcovO]
      exact cover_mono hα0 hα1 hβ0 hβ1 hk1 lab (erase_subset _ _)
    rw [gain_top (notMem_empty v) hv', gain_top (notMem_erase v _) hv', hc, hcov0, hn, hzero,
      height_step, height_step, ite_eq_left rfl, ite_eq_right (by omega), mul_zero, sub_zero,
      one_mul, one_mul, mul_one_div] at h1
    linarith [(div_le_div_iff_of_pos_right hkβ).mp h1]

end Attain

/-! ## Equal batches and the best schedule -/

section Corollary

variable {α β : ℝ} {k l : ℕ}

/-- `G` with `γ/k` written as `(1-β)/(k-β)`. -/
lemma G_eq (α β : ℝ) (hk : 1 ≤ k) (q : ℕ → ℕ) (l : ℕ) :
    G α β k q l = (1 - β) / (k - β)
      * ∑ i ∈ range l, (1 - α * ((1 - β) / (k - β))) ^ i * (α + (1 - α) * q i) := by
  have hk' : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have h : gam β k / k = (1 - β) / (k - β) := by unfold gam; field_simp
  unfold G value
  rw [mul_div_assoc, h]

/-- **Equal batches.** For `l` batches of the same size `q`, so `k = ql`, and `α > 0`,
`G = ((q(1-α)+α)/α) [1 - (1 - α(1-β)/(k-β))^l]`. -/
theorem G_equal_sizes (hα : 0 < α) (q l : ℕ) (hq : 1 ≤ q) (hl : 1 ≤ l) :
    G α β (q * l) (fun _ => q) l
      = (q * (1 - α) + α) / α * (1 - (1 - α * (1 - β) / ((q * l : ℕ) - β)) ^ l) := by
  have hk : 1 ≤ q * l := Nat.mul_pos hq hl
  have h := weight_sum α β (q * l) l
  unfold weight at h
  rw [← mul_sum] at h
  rw [G_eq α β hk, ← sum_mul, mul_div_assoc α, ← h]
  field_simp
  ring

/-- The sizes `k-l+1, 1, …, 1`. -/
def front (k l : ℕ) (i : ℕ) : ℕ := if i = 0 then k - l + 1 else 1

lemma front_sum (hl : 1 ≤ l) (hlk : l ≤ k) : ∑ i ∈ range l, front k l i = k := by
  obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
  rw [sum_range_succ']
  simp [front]
  omega

lemma front_pos (i : ℕ) : 1 ≤ front k l i := by unfold front; split_ifs <;> omega

/-- **One batch followed by single items, the value.** The sizes `k-l+1, 1, …, 1` give
`G = γ(1-α)(1 - l/k) + (1/α)[1 - (1-αγ/k)^l]` for `α > 0`. -/
theorem G_front (hα : 0 < α) (hl : 1 ≤ l) (hlk : l ≤ k) :
    G α β k (front k l) l
      = gam β k * (1 - α) * (1 - l / k) + 1 / α * (1 - (1 - α * gam β k / k) ^ l) := by
  have hk0 : (k : ℝ) ≠ 0 := by exact_mod_cast (show k ≠ 0 by omega)
  have hs := geom_sum_mul (1 - α * gam β k / k) l
  have hsum : ∑ i ∈ range l, (1 - α * gam β k / k) ^ i * (α + (1 - α) * front k l i)
      = ∑ i ∈ range l, (1 - α * gam β k / k) ^ i + (1 - α) * (k - l) := by
    obtain ⟨m, rfl⟩ : ∃ m, l = m + 1 := ⟨l - 1, by omega⟩
    rw [sum_range_succ', sum_range_succ' (fun i => (1 - α * gam β k / k) ^ i)]
    have e : ∀ i ∈ range m, (1 - α * gam β k / k) ^ (i + 1)
        * (α + (1 - α) * (front k (m + 1) (i + 1) : ℝ)) = (1 - α * gam β k / k) ^ (i + 1) := by
      intro i _
      simp [front]
    rw [sum_congr rfl e]
    have e0 : (front k (m + 1) 0 : ℝ) = k - (m + 1 : ℕ) + 1 := by
      simp only [front, ↓reduceIte]
      rw [Nat.cast_add, Nat.cast_sub hlk, Nat.cast_one]
    rw [e0]
    ring
  have h1 : 1 - (1 - α * gam β k / k) ^ l
      = α * (gam β k / k * ∑ i ∈ range l, (1 - α * gam β k / k) ^ i) := by
    linear_combination hs
  unfold G value
  rw [hsum, h1]
  field_simp
  ring

/-- **The best schedule.** Among all sizes `q_0, …, q_{l-1} ≥ 1` with sum `k`,
the sizes `k-l+1, 1, …, 1` have the largest `G`. -/
theorem G_le_front (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl : 1 ≤ l)
    {q : ℕ → ℕ} (hq : ∀ i < l, 1 ≤ q i) (hk : ∑ i ∈ range l, q i = k) :
    G α β k q l ≤ G α β k (front k l) l := by
  have hlk : l ≤ k := by
    calc l = ∑ _i ∈ range l, 1 := by simp
      _ ≤ _ := sum_le_sum fun i hi => hq i (mem_range.mp hi)
      _ = k := hk
  have hk1 : 1 ≤ k := hl.trans hlk
  obtain ⟨h0, h1⟩ := decay_bounds hα0 hα1 hβ0 hβ1 hk1
  obtain ⟨z, hz⟩ : ∃ z, z = 1 - α * ((1 - β) / (k - β)) := ⟨_, rfl⟩
  rw [G_eq α β hk1, G_eq α β hk1, ← hz]
  rw [← hz] at h0 h1
  refine mul_le_mul_of_nonneg_left ?_ (first_bounds hβ0 hβ1 hk1).1.le
  -- both sums are `Σ z^i` plus the weighted extra items
  have split : ∀ p : ℕ → ℕ, ∑ i ∈ range l, z ^ i * (α + (1 - α) * (p i : ℝ))
      = ∑ i ∈ range l, z ^ i + (1 - α) * ∑ i ∈ range l, z ^ i * ((p i : ℝ) - 1) := by
    intro p
    rw [mul_sum, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by ring
  have hfront : ∑ i ∈ range l, z ^ i * ((front k l i : ℝ) - 1) = k - l := by
    rw [sum_eq_single_of_mem 0 (mem_range.mpr hl)]
    · simp only [front, ↓reduceIte, pow_zero, one_mul]
      rw [Nat.cast_add, Nat.cast_sub hlk, Nat.cast_one]; ring
    · intro i _ hi
      simp [front, hi]
  have hother : ∑ i ∈ range l, z ^ i * ((q i : ℝ) - 1) ≤ k - l := by
    calc ∑ i ∈ range l, z ^ i * ((q i : ℝ) - 1) ≤ ∑ i ∈ range l, ((q i : ℝ) - 1) := by
          refine sum_le_sum fun i hi => mul_le_of_le_one_left ?_ (pow_le_one₀ h0 h1)
          rw [sub_nonneg]
          exact_mod_cast hq i (mem_range.mp hi)
      _ = k - l := by
          rw [sum_sub_distrib, ← hk]; simp
  rw [split, split, hfront]
  linarith [mul_le_mul_of_nonneg_left hother (sub_nonneg.mpr hα1)]

/-- **The best schedule is a schedule.** For `1 ≤ l ≤ k` the sizes `k-l+1, 1, …, 1` are at least one
and sum to `k`, and no other schedule of `l` rounds has a larger `G`. -/
theorem best_schedule (hα0 : 0 ≤ α) (hα1 : α ≤ 1) (hβ0 : 0 ≤ β) (hβ1 : β < 1) (hl : 1 ≤ l)
    (hlk : l ≤ k) :
    (∀ i, 1 ≤ front k l i) ∧ ∑ i ∈ range l, front k l i = k ∧
      ∀ q : ℕ → ℕ, (∀ i < l, 1 ≤ q i) → ∑ i ∈ range l, q i = k →
        G α β k q l ≤ G α β k (front k l) l :=
  ⟨front_pos, front_sum hl hlk, fun _ hq hk => G_le_front hα0 hα1 hβ0 hβ1 hl hq hk⟩

end Corollary

end WeaklyModularCurvature.Schedule
