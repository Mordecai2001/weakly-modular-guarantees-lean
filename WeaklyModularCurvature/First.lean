import WeaklyModularCurvature.Joint

/-! # Full credit for the first batch
The inverse-curvature assumption compares a round-start gain to its singleton.
In round zero the two gains agree. We keep this credit even when batches overlap O.
-/
noncomputable section
open Finset
namespace WeaklyModularCurvature
variable {V : Type*} [DecidableEq V]

def firstLine (b x : ℝ) (l i : ℕ) (y : ℝ) : ℝ :=
  if i = 0 then x else x - b * (((l : ℝ) * y - x) / (l - 1))

def firstY (a b x : ℝ) (l : ℕ) : ℕ → ℝ
  | 0 => 0
  | i+1 => firstY a b x l i + x / l *
      max (1 - a * firstY a b x l i) (firstLine b x l i (firstY a b x l i))

lemma firstY_succ (a b x : ℝ) (l i : ℕ) :
    firstY a b x l (i+1) = firstY a b x l i + x / l *
      max (1 - a * firstY a b x l i) (firstLine b x l i (firstY a b x l i)) := rfl

lemma firstY_one (a b x : ℝ) (l : ℕ) (hx : x ≤ 1) : firstY a b x l 1 = x/l := by
  simp [firstY, firstLine, max_eq_left hx]

lemma firstLine_spec {b x y : ℝ} {l i : ℕ} (hi : 0 < i) (hil : i < l)
    (hb : 0 ≤ b) (hy : x/l ≤ y) (hyx : y ≤ x) :
    x - b*y ≤ firstLine b x l i y ∧ firstLine b x l i y ≤ x ∧
    (l : ℝ) * (x - b * (y - x/l) - firstLine b x l i y) = x - firstLine b x l i y := by
  have hl : (1:ℝ) < l := by exact_mod_cast (show 1 < l by omega)
  have hp : (0:ℝ) < l := by linarith
  have hd : (0:ℝ) < l - 1 := by linarith
  have h1 : x ≤ y * l := (div_le_iff₀ hp).mp hy
  have h2 : ((l:ℝ)*y-x)/(l-1) ≤ y := (div_le_iff₀ hd).mpr (by nlinarith)
  have h3 : 0 ≤ ((l:ℝ)*y-x)/(l-1) := div_nonneg (by nlinarith) hd.le
  rw [firstLine, ite_eq_right hi.ne']
  refine ⟨sub_le_sub_left (mul_le_mul_of_nonneg_left h2 hb) _, sub_le_self _ (mul_nonneg hb h3), ?_⟩
  field_simp
  ring

lemma firstY_bounds (a b x : ℝ) (l : ℕ) (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb : 0 ≤ b)
    (hx0 : 0 ≤ x) (hx1 : x ≤ 1) : ∀ i ≤ l,
    0 ≤ firstY a b x l i ∧ firstY a b x l i ≤ (i:ℝ)*(x/l) ∧
    (0 < i → x/l ≤ firstY a b x l i) := by
  intro i
  induction i with
  | zero => simp [firstY]
  | succ i ih =>
    intro hi
    obtain ⟨h0,h1,h2⟩ := ih (by omega)
    have hl : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
    have hh : 0 ≤ x/l := div_nonneg hx0 hl.le
    have hil : (i:ℝ) ≤ l := by exact_mod_cast (show i ≤ l by omega)
    have hlx : (l:ℝ)*(x/l) = x := by field_simp
    have hy : firstY a b x l i ≤ x := by linarith [mul_le_mul_of_nonneg_right hil hh]
    have ht : firstLine b x l i (firstY a b x l i) ≤ x := by
      rcases Nat.eq_zero_or_pos i with e|p
      · simp [e,firstLine]
      exact (firstLine_spec p hi hb (h2 p) hy).2.1
    have ha := mul_le_of_le_one_left h0 ha1
    have g0 : 0 ≤ max (1-a*firstY a b x l i) (firstLine b x l i (firstY a b x l i)) :=
      le_trans (by linarith) (le_max_left _ _)
    have g1 : max (1-a*firstY a b x l i) (firstLine b x l i (firstY a b x l i)) ≤ 1 :=
      max_le (sub_le_self _ (mul_nonneg ha0 h0)) (ht.trans hx1)
    have inc := mul_nonneg hh g0
    have lim := mul_le_mul_of_nonneg_left g1 hh
    refine ⟨?_,?_,?_⟩
    · rw [firstY_succ]; linarith
    · rw [firstY_succ]; push_cast; linarith
    · intro _
      rcases Nat.eq_zero_or_pos i with e|p
      · subst i; exact (firstY_one a b x l hx1).ge
      rw [firstY_succ]; linarith [h2 p]

lemma firstLine_bounds {a b x : ℝ} {l i : ℕ} (hi : i < l) (ha0 : 0 ≤ a)
    (ha1 : a ≤ 1) (hb : 0 ≤ b) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    x - b * firstY a b x l i ≤ firstLine b x l i (firstY a b x l i) ∧
    firstLine b x l i (firstY a b x l i) ≤ x := by
  obtain ⟨_,h,h'⟩ := firstY_bounds a b x l ha0 ha1 hb hx0 hx1 i hi.le
  rcases Nat.eq_zero_or_pos i with e|p
  · simp [e,firstLine,firstY]
  have hl : (0:ℝ) < l := by exact_mod_cast (show 0 < l by omega)
  have hy : firstY a b x l i ≤ x := by
    have e : (l:ℝ)*(x/l) = x := by field_simp
    linarith [mul_le_mul_of_nonneg_right (show (i:ℝ) ≤ l by exact_mod_cast hi.le)
      (div_nonneg hx0 hl.le)]
  have hs := firstLine_spec p hi hb (h' p) hy
  exact ⟨hs.1,hs.2.1⟩

lemma first_overlap {q K L s b x t y h Φ : ℝ}
    (hq : 0 < q) (hl : 0 < L) (hs : s ≤ q) (hk : s ≤ q*L-K)
    (_hb : 0 ≤ b) (hΦ : 0 ≤ Φ) (ht : (1-b)*x ≤ t) (ht' : t ≤ x)
    (he : L*(x-b*(y-h)-t) = x-t) (hh : h*L = x) :
    K * (t * Φ) ≤ q * L * ((x - b*(y-h))*Φ -
      (1-b)*(h*Φ/q*(q*L-K)) - b*(s/q*(h*Φ))) := by
  have hx := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr ht')
  have hz := mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr ht)
  have hw : K*t ≤ q*L*(x-b*(y-h)) - (1-b)*x*(q*L-K) - b*s*x := by
    linarith [congrArg (fun u : ℝ => q*u) he]
  have hu := mul_le_mul_of_nonneg_right hw hΦ
  rw [show q*L*((x-b*(y-h))*Φ-(1-b)*(h*Φ/q*(q*L-K))-b*(s/q*(h*Φ))) =
    (q*L*(x-b*(y-h))-(1-b)*x*(q*L-K)-b*s*x)*Φ by
      rw [← hh]; field_simp]
  linarith

lemma inv_first (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (β : ℝ) (l : ℕ)
    (hinv : RunInvCurvStart F Q l β) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i)) :
    ∀ i ≤ l, (1 - β) * PoutSum F Q O i + (if i = 0 then 0 else β * Pout F Q O 0) ≤ ∑ a ∈ runA Q i \ O, gain F ∅ a := by
  intro i
  induction i with
  | zero => intro _; simp [PoutSum, runA]
  | succ i ih =>
    intro hi
    have ih' := ih (by omega)
    have hdisj := hQdisj i (by omega)
    have hset : runA Q (i + 1) \ O = (runA Q i \ O) ∪ (Q i \ O) := by
      rw [runA_succ, Finset.union_sdiff_distrib]
    have hd : Disjoint (runA Q i \ O) (Q i \ O) :=
      Finset.disjoint_of_subset_left Finset.sdiff_subset
        (Finset.disjoint_of_subset_right Finset.sdiff_subset hdisj.symm)
    rw [hset, Finset.sum_union hd]
    have hc : (1 - β) * Pout F Q O i ≤ ∑ a ∈ Q i \ O, gain F ∅ a := by
      unfold Pout; rw [Finset.mul_sum]
      exact Finset.sum_le_sum (fun t ht => hinv i (by omega) t (Finset.mem_sdiff.mp ht).1)
    rw [PoutSum_succ]
    have e : (1 - β) * (PoutSum F Q O i + Pout F Q O i)
        = (1 - β) * PoutSum F Q O i + (1 - β) * Pout F Q O i := by ring
    rw [ite_eq_right (Nat.succ_ne_zero _)]
    rcases Nat.eq_zero_or_pos i with hi0 | hp
    · subst i
      have hzero : Pout F Q O 0 = ∑ a ∈ Q 0 \ O, gain F ∅ a := rfl
      simp only [PoutSum, range_zero, sum_empty, runA, empty_sdiff, sum_empty] at ih' ⊢
      rw [hzero]; ring_nf; exact le_rfl
    · rw [ite_eq_right hp.ne'] at ih'
      linarith

/-- Exact singleton credit on the initial batch. -/
theorem superadd_first (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q l : ℕ) (γ η β : ℝ) (hη : 0 ≤ η) (hF0 : F ∅ = 0)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηempty : RunSuperadd F Q (q * l) l η)
    (hinv : RunInvCurvStart F Q l β) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hO : O.card ≤ q * l) (i : ℕ) (hi : i < l) :
    γ * η * F O + η * (1 - β) * PoutSum F Q O i + η * (if i = 0 then 0 else β * Pout F Q O 0) ≤ F (runA Q i ∪ O) := by
  have hE := hηempty i hi (runA Q i ∪ O) Finset.subset_union_left
    (le_trans (Finset.card_le_card (fun x hx => by
      simp only [Finset.mem_sdiff, Finset.mem_union] at hx; tauto)) hO)
  rw [Finset.empty_union, hF0, sub_zero] at hE
  have hsplitAO : ∑ j ∈ runA Q i ∪ O, gain F ∅ j
      = ∑ j ∈ O, gain F ∅ j + ∑ j ∈ runA Q i \ O, gain F ∅ j := by
    rw [show runA Q i ∪ O = O ∪ (runA Q i \ O) by
      rw [Finset.union_sdiff_self_eq_union, Finset.union_comm]]
    exact Finset.sum_union Finset.disjoint_sdiff
  rw [hsplitAO] at hE
  have h0 : runA Q 0 = (∅ : Finset V) := rfl
  have hγO := hγrat 0 (by omega) O (by rw [h0]; exact Finset.disjoint_empty_left _) hO
  rw [h0, Finset.empty_union, hF0, sub_zero] at hγO
  have hinvA := inv_first F Q O β l hinv hQdisj i hi.le
  have h1 : η * (γ * F O) ≤ η * ∑ j ∈ O, gain F ∅ j := mul_le_mul_of_nonneg_left hγO hη
  have h2 : η * ((1 - β) * PoutSum F Q O i + (if i = 0 then 0 else β * Pout F Q O 0)) ≤ η * ∑ j ∈ runA Q i \ O, gain F ∅ j :=
    mul_le_mul_of_nonneg_left hinvA hη
  nlinarith

set_option maxHeartbeats 800000 in
theorem first_rigidity (a b γ η q Φ : ℝ) (l : ℕ) (Fs G P Po m s Kc : ℕ → ℝ)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hγ : 0 < γ) (hγ1 : γ ≤ 1)
    (hη : 0 ≤ η) (hη1 : η ≤ 1) (hq : 0 < q) (hΦ : 0 ≤ Φ) (hF0 : Fs 0 = 0)
    (hK0 : Kc 0 = q * l) (hK : ∀ i < l, Kc (i + 1) = Kc i - s i)
    (hKl : ∀ i ≤ l, ((l - i : ℕ) : ℝ) * q ≤ Kc i)
    (hs : ∀ i < l, 0 ≤ s i ∧ s i ≤ q) (hm : ∀ i < l, 0 ≤ m i)
    (h1 : ∀ i < l, γ * G i ≤ P i + (Kc i - s i) * m i)
    (h2 : ∀ i < l, η * (P i + Po i) ≤ Fs (i + 1) - Fs i)
    (hd1 : ∀ i < l, (q - s i) * m i ≤ Po i) (hd2 : ∀ i < l, s i * m i ≤ P i)
    (hga : ∀ i < l, Φ + η * (1 - a) * ∑ j ∈ range i, Po j - Fs i ≤ G i)
    (hgb : ∀ i < l, 0 < i → γ * η * Φ + η * (1 - b) * ∑ j ∈ range i, Po j + η * b * Po 0 - Fs i ≤ G i) :
    firstY a b (γ * η) l l * Φ ≤ Fs l ∧
    (0 < γ*η → γ*η < 1 → 0 < Φ → Fs l = firstY a b (γ*η) l l * Φ →
      ∀ j < l, Fs j = firstY a b (γ*η) l j * Φ ∧
        Fs (j+1) = firstY a b (γ*η) l (j+1) * Φ ∧
        (q < Kc j → Fs (j+1)-Fs j = η*q*m j) ∧
        (firstY a b (γ*η) l (j+1) = firstY a b (γ*η) l j +
          γ*η/l*(1-a*firstY a b (γ*η) l j) →
          Kc j = q*l ∧ G j = (1-a*firstY a b (γ*η) l j)*Φ)) := by
  rcases Nat.eq_zero_or_pos l with hl0 | hlpos
  · subst hl0; simp [firstY, hF0]
  obtain ⟨x, hx⟩ : ∃ x, x = γ * η := ⟨_, rfl⟩
  simp only [← hx]
  have hx0 : 0 ≤ x := by rw [hx]; exact mul_nonneg hγ.le hη
  have hx1 : x ≤ 1 := by rw [hx]; nlinarith
  have hlR : (0 : ℝ) < l := by exact_mod_cast hlpos
  obtain ⟨h, hh⟩ : ∃ h, h = x / l := ⟨_, rfl⟩
  have hhl : h * l = x := by rw [hh]; field_simp
  have hh0 : 0 ≤ h := by rw [hh]; exact div_nonneg hx0 hlR.le
  obtain ⟨y, hy⟩ : ∃ y : ℕ → ℝ, y = firstY a b x l := ⟨_, rfl⟩
  simp only [← hy]
  have hy0 : y 0 = 0 := by rw [hy]; rfl
  have hysucc : ∀ i, y (i + 1) = y i + h * max (1 - a * y i) (firstLine b x l i (y i)) := by
    intro i; rw [hy, hh]; rfl
  have hyb : ∀ i ≤ l, 0 ≤ y i ∧ y i ≤ x := by
    intro i hi
    obtain ⟨h0, h1', -⟩ := firstY_bounds a b x l ha0 ha1 hb0 hx0 hx1 i hi
    rw [hy]
    refine ⟨h0, le_trans h1' ?_⟩
    have hil : (i : ℝ) ≤ l := by exact_mod_cast hi
    have := mul_le_mul_of_nonneg_right hil (div_nonneg hx0 hlR.le)
    have e : (l : ℝ) * (x / l) = x := by field_simp
    linarith
  have htb : ∀ i < l, x-b*y i ≤ firstLine b x l i (y i) ∧ firstLine b x l i (y i) ≤ x := by
    intro i hi; rw [hy]; exact firstLine_bounds hi ha0 ha1 hb0 hx0 hx1
  -- the step `d_j = h g(y_j)` lies in `[0, h]`
  have hdd : ∀ j < l, 0 ≤ y (j + 1) - y j ∧ y (j + 1) - y j ≤ h := by
    intro j hj
    obtain ⟨h0, h1'⟩ := hyb j hj.le
    have hay : a * y j ≤ y j := mul_le_of_le_one_left h0 ha1
    have hay0 : 0 ≤ a * y j := mul_nonneg ha0 h0
    have g0 : 0 ≤ max (1 - a * y j) (firstLine b x l j (y j)) := le_trans (by linarith) (le_max_left _ _)
    have g1 : max (1 - a * y j) (firstLine b x l j (y j)) ≤ 1 := max_le (by linarith) ((htb j hj).2.trans hx1)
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
      max 0 ((q - s j) / q * ((y (j + 1) - y j) * Φ) - η * (q - s j) * m j) := ⟨_, fun _ => rfl⟩
  obtain ⟨Z, hZ⟩ : ∃ Z : ℕ → ℝ, ∀ i, Z i = ∑ j ∈ range i, η * (q - s j) * m j :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨Θ, hΘ⟩ : ∃ Θ : ℕ → ℝ, ∀ i, Θ i = ∑ j ∈ range i, s j / q * ((y (j + 1) - y j) * Φ) :=
    ⟨_, fun _ => rfl⟩
  obtain ⟨PS, hPS⟩ : ∃ PS : ℕ → ℝ, ∀ i, PS i = ∑ j ∈ range i, Po j := ⟨_, fun _ => rfl⟩
  have hWs_succ : ∀ i, Ws (i + 1)
      = Ws i + max 0 ((q - s i) / q * ((y (i + 1) - y i) * Φ) - η * (q - s i) * m i) := by
    intro i; rw [hWs, hWs, sum_range_succ]
  have hWs0 : ∀ i, 0 ≤ Ws i := by
    intro i; rw [hWs]; exact sum_nonneg fun j _ => le_max_left _ _
  have hZid : ∀ i, y i * Φ - Θ i ≤ Z i + Ws i := by
    intro i
    induction i with
    | zero => simp [hZ, hWs, hΘ, hy0]
    | succ i ih =>
      rw [hWs_succ]
      simp only [hZ, hΘ, sum_range_succ] at ih ⊢
      have key : (q - s i) / q + s i / q = 1 := by field_simp; ring
      have H := le_max_right (0:ℝ) ((q-s i)/q*((y (i+1)-y i)*Φ)-η*(q-s i)*m i)
      have hk := congrArg (fun u : ℝ => u*((y (i+1)-y i)*Φ)) key
      linarith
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
      ((l - i : ℕ) : ℝ) * q * max (E i) (E i + Ws i) ≤ Kc i * E i ∧
      (0 < x → x < 1 → 0 < Φ → E i = 0 → ∀ j < i,
        E j = 0 ∧ E (j+1) = 0 ∧ (q < Kc j → Fs (j+1)-Fs j = η*q*m j) ∧
        (y (j+1) = y j + h*(1-a*y j) → Kc j = q*l ∧ G j = (1-a*y j)*Φ)) := by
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
      obtain ⟨hEi, hinv, hist⟩ := ih (by omega)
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
        have hZeq := hZid i
        have t1 := mul_le_mul_of_nonneg_left hZeq (sub_nonneg.mpr hc1)
        have t2 := mul_nonneg hc0 (hWs0 i)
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
      obtain ⟨g, hg⟩ : ∃ g, g = max (1 - a * y i) (firstLine b x l i (y i)) := ⟨_, rfl⟩
      have hstar : Kc i * (g * Φ) - q * l * M ≤ q * l * G i := by
        have ca := pair 1 a ha0 ha1 (by
          have := mul_le_mul_of_nonneg_left hyix ha0; linarith)
          (by rw [hPS i, one_mul]; exact hga i hil)
        rcases le_total (firstLine b x l i (y i)) (1-a*y i) with hle | hle
        · rw [hg,max_eq_left hle]; exact ca
        rw [hg,max_eq_right hle]
        rcases Nat.eq_zero_or_pos i with i0 | ip
        · subst i
          simp only [firstLine,hy0,↓reduceIte,mul_zero,sub_zero] at hle ⊢ ca
          rw [show x = 1 by linarith]; exact ca
        have s0 := (hs 0 hlpos).2
        have hs0 : s 0 ≤ q*l-Kc i := by
          rw [← hssum i hil.le]
          exact single_le_sum (f := s) (fun j hj => (hs j (by
            have := mem_range.mp hj; omega)).1) (mem_range.mpr ip)
        have wy : x/l ≤ y i := by
          rw [hy]; exact (firstY_bounds a b x l ha0 ha1 hb0 hx0 hx1 i hil.le).2.2 ip
        have spec := firstLine_spec ip hil hb0 wy hyix
        have ht : (1-b)*x ≤ firstLine b x l i (y i) := by
          linarith [spec.1,mul_le_mul_of_nonneg_left hyix hb0]
        have hoff := first_overlap hq hlR s0 hs0 hb0 hΦ ht spec.2.1
          (show (l:ℝ)*(x-b*(y i-h)-firstLine b x l i (y i)) = x-firstLine b x l i (y i)
            by rw [hh]; exact spec.2.2) hhl
        have W0 : h*Φ-s 0/q*(h*Φ) ≤ η*Po 0+Ws i := by
          have w : Ws 1 ≤ Ws i := by
            rw [hWs,hWs]
            exact sum_le_sum_of_subset_of_nonneg (range_mono ip)
              (fun j _ _ => le_max_left _ _)
          have z1 := hZid 1
          have hy1 : y 1 = h := by rw [hy,hh]; exact firstY_one a b x l hx1
          simp only [hZ,hΘ,sum_range_one,hy0,hy1,sub_zero] at z1
          linarith [mul_le_mul_of_nonneg_left (hd1 0 hlpos) hη]
        have W : y i*Φ-h*Φ/q*(q*l-Kc i) ≤ η*PS i+Ws i := by
          linarith [hZid i,hΘle i hil.le,hZPS i hil.le]
        have gg := hgb i hil ip
        rw [← hx,← hPS i] at gg
        have key : (x-b*(y i-h))*Φ-(1-b)*(h*Φ/q*(q*l-Kc i))-b*(s 0/q*(h*Φ)) ≤ G i+M := by
          linarith only [gg,hFs,hWM,mul_le_mul_of_nonneg_left W (sub_nonneg.mpr hb1),
            mul_le_mul_of_nonneg_left W0 hb0]
        linarith only [hoff,mul_le_mul_of_nonneg_left key (mul_nonneg hq.le hlR.le)]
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
      have hez : -(q*M)+(Kc i-q)*max e z ≤ Kc i*z := by
        rcases le_total z e with h | h
        · rw [max_eq_left h]; exact hzineq
        rw [max_eq_right h]
        linarith [mul_nonneg hq.le (he0.trans h),mul_nonneg hq.le hM0]
      have step := joint_step q (Kc i) ((l - i : ℕ) : ℝ) (s i) (E i) (E i + Ws i) (max e z) z hq hr1 hKr
        hsiq hEi (by rw [← hM]; exact hinv) (he0.trans (le_max_left _ _)) (by rw [← hM]; exact hez)
      have hE1 : E (i + 1) = E i + z := by
        rw [hE (i + 1), hE i, hz, hR, hyi1]; ring
      have hW1 : E (i + 1) + Ws (i + 1)
          = E i + Ws i + s i / q * z + (1 - s i / q) * max e z := by
        have key : (q-s i)/q*((y (i+1)-y i)*Φ)-η*(q-s i)*m i =
            (1-s i/q)*(e-z) := by rw [hyi1,he,hz]; field_simp; ring
        rw [hE1,hWs_succ,key]
        have p : 0 ≤ 1-s i/q := sub_nonneg.mpr ((div_le_one hq).mpr hsiq)
        rcases le_total z e with h|h
        · rw [max_eq_left h,max_eq_right (mul_nonneg p (sub_nonneg.mpr h))]; ring
        rw [max_eq_right h,max_eq_left (mul_nonpos_of_nonneg_of_nonpos p (sub_nonpos.mpr h))]; ring
      have hr' : ((l - (i + 1) : ℕ) : ℝ) = ((l - i : ℕ) : ℝ) - 1 := by
        rw [show l - i = l - (i + 1) + 1 by omega]; push_cast; ring
      obtain ⟨hA, hB⟩ := step
      refine ⟨by rw [hE1]; exact hA, by rw [hW1, hE1, hK i hil, hr']; exact hB, ?_⟩
      intro xp x1 fp heq
      have hhpos : 0 < h := by rw [hh]; exact div_pos xp hlR
      have kq : q ≤ Kc i := (le_mul_of_one_le_left hq.le hr1).trans hKr
      have hstrong : -(q*(x*M)) + (Kc i-q)*e ≤ Kc i*z := by
        have t1 := mul_le_mul_of_nonneg_left hstar hh0
        have t2 := mul_le_mul_of_nonneg_left hstar2 hq.le
        have e4 : h*(q*l*G i) = q*(x*G i) := by rw [← hhl]; ring
        have e5 : h*(q*l*M) = q*(x*M) := by rw [← hhl]; ring
        rw [hz,he]; linarith only [t1,t2,e4,e5]
      have hnon := mul_nonneg (sub_nonneg.mpr kq) he0
      have hMzero : M = 0 := by
        by_contra hn
        have hpos := mul_pos hq (mul_pos (sub_pos.mpr x1) (lt_of_le_of_ne hM0 (Ne.symm hn)))
        have lower : q*M ≤ Kc i * E i := by
          exact le_trans (mul_le_mul_of_nonneg_right (le_mul_of_one_le_left hq.le hr1) hM0) hinv
        have zz : z = - E i := by linarith only [heq,hE1]
        rw [zz] at hstrong
        linarith only [hstrong,lower,hpos,hnon]
      have ee : E i = 0 := by linarith only [hMzero,hEi,hEM]
      have zz : z = 0 := by linarith only [ee,hE1,heq]
      rw [zz,hMzero] at hstrong
      intro j hj
      rcases Nat.eq_or_lt_of_le (show j ≤ i by omega) with hj'|hj'
      · subst j
        refine ⟨ee,heq,?_,?_⟩
        · intro hk
          have he' : e = 0 := by
            by_contra hne
            linarith only [hstrong,mul_pos (sub_pos.mpr hk) (lt_of_le_of_ne he0 (Ne.symm hne))]
          linarith only [he',he,hR]
        intro line
        have gl : g = 1-a*y i := mul_left_cancel₀ hhpos.ne' (by linarith only [line,hyi1])
        have gu : q*l*G i ≤ Kc i*(g*Φ) := by
          have D1 := mul_le_mul_of_nonneg_left hstar2 hq.le
          have D2 := mul_nonneg (sub_nonneg.mpr kq) he0
          apply le_of_mul_le_mul_left _ hhpos
          have D3 : h*(q*l*G i) = q*(x*G i) := by rw [← hhl]; ring
          rw [D3]
          rw [he] at D2
          rw [show R = h*g*Φ by linarith only [hz,zz]] at D1 D2
          linarith only [D1,D2]
        have lo : g*Φ-(1-a)*(h*Φ/q*(q*l-Kc i)) ≤ G i := by
          have H := hga i hil
          rw [← hPS i] at H
          have t : y i*Φ-h*Φ/q*(q*l-Kc i) ≤ η*PS i+Ws i := by
            linarith [hZid i,hΘle i hil.le,hZPS i hil.le]
          have ww : Ws i = 0 := by linarith only [hWM,hMzero,ee,hWs0 i]
          rw [ww] at t
          rw [gl]
          linarith only [H,hFs,ee,mul_le_mul_of_nonneg_left t (sub_nonneg.mpr ha1)]
        have kp : 0 < q*l := mul_pos hq hlR
        have cost : q*l*((1-a)*(h*Φ/q*(q*l-Kc i))) =
            (1-a)*x*Φ*(q*l-Kc i) := by rw [← hhl]; field_simp
        have kfull : Kc i = q*l := by
          by_contra hn
          have gap : 0 < g-(1-a)*x := by
            linarith only [gl,x1,mul_le_mul_of_nonneg_left hyix ha0]
          have pos := mul_pos (mul_pos gap fp) (sub_pos.mpr (lt_of_le_of_ne hKle hn))
          linarith only [gu,mul_le_mul_of_nonneg_left lo kp.le,cost,pos]
        rw [kfull] at lo gu
        have hlower : g*Φ ≤ G i := by simpa using lo
        exact ⟨kfull,by rw [← gl]; exact le_antisymm (le_of_mul_le_mul_left gu kp) hlower⟩
      exact hist xp x1 fp ee j hj'
  obtain ⟨hEl, _,tight⟩ := inv l le_rfl
  rw [hE] at hEl
  refine ⟨by linarith,?_⟩
  intro hp h1 hf eq j hj
  obtain ⟨a1,a2,a3,a4⟩ := tight hp h1 hf (by rw [hE,eq,sub_self]) j hj
  rw [hE] at a1 a2
  rw [← hh]
  exact ⟨sub_eq_zero.mp a1,sub_eq_zero.mp a2,a3,a4⟩

/-! ### Theorem 3 for runs -/

/-- The strengthened joint guarantee for every legal run. -/
theorem first_facts (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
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
    firstY (1 - (1 - α) / η) β (γ * η) l l * F O ≤ F (runA Q l) ∧
    (0 < γ*η → γ*η < 1 → 0 < F O → F (runA Q l) = (firstY (1 - (1 - α) / η) β (γ * η) l) l * F O →
      ∀ j < l, F (runA Q j) = (firstY (1 - (1 - α) / η) β (γ * η) l) j * F O ∧
        F (runA Q (j+1)) = (firstY (1 - (1 - α) / η) β (γ * η) l) (j+1) * F O ∧
        (q < (Kn Q O j : ℝ) → F (runA Q (j+1))-F (runA Q j) = η*q*mm F Q j) ∧
        ((firstY (1 - (1 - α) / η) β (γ * η) l) (j+1) = (firstY (1 - (1 - α) / η) β (γ * η) l) j +
          γ*η/l*(1-(1 - (1 - α) / η)*(firstY (1 - (1 - α) / η) β (γ * η) l) j) →
          (Kn Q O j : ℝ) = q*l ∧ F (runA Q j ∪ O) - F (runA Q j) = (1-(1 - (1 - α) / η)*(firstY (1 - (1 - α) / η) β (γ * η) l) j)*F O)) := by
  obtain ⟨ha0, ha1, ha⟩ := credit_a_facts α η hα1 hαη
  have hη : 0 ≤ η := by linarith
  have hQne : ∀ i < l, (Q i).Nonempty := fun i hi => by
    rw [← Finset.card_pos, hQcard i hi]; exact hq
  have hFO : 0 ≤ F O := by have := hmono ∅ O (Finset.empty_subset _); linarith
  have B := fun i hi => round_basic_run F Q O q l γ η hq hγ hF0 hmono hγrat hηrat hQcard hQdisj
    hgreedy hO i hi
  exact first_rigidity (1 - (1 - α) / η) β γ η (q : ℝ) (F O) l (fun i => F (runA Q i))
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
    (fun i hi ip => by
      have := superadd_first F Q O q l γ η β hη hF0 hγrat hηempty hinv hQdisj
        (le_of_eq hO) i hi
      rw [ite_eq_right ip.ne'] at this
      unfold PoutSum at this
      linarith)


theorem first_bound_run (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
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
    firstY (1 - (1 - α) / η) β (γ * η) l l * F O ≤ F (runA Q l) :=
  (first_facts F Q O q l γ η α β hq hγ hγ1 hη1 hα1 hαη hβ0 hβ1 hF0 hmono hγrat hηrat hcurv hinv hηempty hQcard hQdisj hgreedy hO).1

/-- **Theorem 3, the joint bound**, from the parameters of the whole function: Definition 1 for
all disjoint `S` and `T`, Definition 2 for all disjoint `S` and `T`, and Definitions 3 and 4. -/
theorem first_bound (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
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
    firstY (1 - (1 - α) / η) β (γ * η) l l * F O ≤ F (runA Q l) :=
  first_bound_run F Q O q l γ η α β hq hγ hγ1 hη1 hα1 hαη hβ0 hβ1 hF0 hmono
    (runSubmodRatio_of F Q (q * l) l γ (fun S T h _ => hγall S T h))
    (fun i hi => hηall (runA Q i) (Q i) (hQdisj i hi).symm)
    (runCurvStart_of F Q _ l α hcurv) (runInvCurvStart_of F Q l β hinv hQdisj)
    (runSuperadd_of F Q (q * l) l η (fun T => hηall ∅ T (Finset.disjoint_empty_left T)))
    hQcard hQdisj hgreedy hO

/-- One-dimensional monotonicity, with strictness when h < 1. -/
lemma first_compare_step {a b x : ℝ} {l i : ℕ} (hi : i < l)
    (ha0 : 0 ≤ a) (ha1 : a ≤ 1) (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    (1 - x/l) * (firstY a b x l i - jointY a b x l i) ≤
      firstY a b x l (i+1) - jointY a b x l (i+1) ∨ firstY a b x l i < jointY a b x l i := by
  rcases lt_or_ge (firstY a b x l i) (jointY a b x l i) with h|h
  · exact Or.inr h
  left
  have ht := (firstLine_bounds hi ha0 ha1 hb0 hx0 hx1).1
  have hdiff : max (1-a*jointY a b x l i) (x-b*jointY a b x l i) ≤
      max (1-a*firstY a b x l i) (firstLine b x l i (firstY a b x l i)) +
      (firstY a b x l i - jointY a b x l i) := by
    apply max_le
    · have h1 := le_max_left (1-a*firstY a b x l i) (firstLine b x l i (firstY a b x l i))
      linarith [mul_nonneg (sub_nonneg.mpr ha1) (sub_nonneg.mpr h)]
    · have h1 := le_max_right (1-a*firstY a b x l i) (firstLine b x l i (firstY a b x l i))
      linarith [mul_nonneg (sub_nonneg.mpr hb1) (sub_nonneg.mpr h)]
  rw [firstY_succ,jointY_succ]
  linarith [mul_le_mul_of_nonneg_left hdiff (div_nonneg hx0 (Nat.cast_nonneg l))]

theorem first_dominates {a b x : ℝ} {l : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb0 : 0 ≤ b) (hb1 : b ≤ 1) (hx0 : 0 ≤ x) (hx1 : x ≤ 1) :
    ∀ i ≤ l, jointY a b x l i ≤ firstY a b x l i := by
  intro i
  induction i with
  | zero => intro _; exact le_rfl
  | succ i ih =>
    intro hi
    have hj := ih (by omega)
    have hl : (1:ℝ) ≤ l := by exact_mod_cast (show 1 ≤ l by omega)
    have hh : x/l ≤ 1 := (div_le_one (by linarith : (0:ℝ)<l)).mpr (by linarith)
    have hstep := (first_compare_step hi ha0 ha1 hb0 hb1 hx0 hx1).resolve_right (not_lt.mpr hj)
    linarith [mul_nonneg (sub_nonneg.mpr hh) (sub_nonneg.mpr hj)]

theorem first_strict {a b x : ℝ} {l i : ℕ} (ha0 : 0 ≤ a) (ha1 : a ≤ 1)
    (hb : 0 < b) (hb1 : b ≤ 1) (hx : 0 < x) (hx1 : x ≤ 1) (hi : 0 < i) (hil : i < l)
    (hswitch : 1-a*jointY a b x l i ≤ x-b*jointY a b x l i) :
    jointY a b x l l < firstY a b x l l := by
  have hl : (1:ℝ)<l := by exact_mod_cast (show 1 < l by omega)
  have hp : (0:ℝ)<l := by linarith
  have hh : 0 < x/l := div_pos hx hp
  have h1 : x/l < 1 := (div_lt_one hp).mpr (by linarith)
  have persist : ∀ j < l, jointY a b x l j < firstY a b x l j →
      jointY a b x l (j+1) < firstY a b x l (j+1) := by
    intro j hj hs
    have hstep := (first_compare_step hj ha0 ha1 hb.le hb1 hx.le hx1).resolve_right (not_lt.mpr hs.le)
    linarith [mul_pos (sub_pos.mpr h1) (sub_pos.mpr hs)]
  have base : jointY a b x l (i+1) < firstY a b x l (i+1) := by
    rcases (first_dominates ha0 ha1 hb.le hb1 hx.le hx1 i hil.le).eq_or_lt with eq|lt
    · obtain ⟨_,h0,h2⟩ := firstY_bounds a b x l ha0 ha1 hb.le hx.le hx1 i hil.le
      have hy : firstY a b x l i < x := by
        have e : (l:ℝ)*(x/l) = x := by field_simp
        linarith [mul_lt_mul_of_pos_right (show (i:ℝ)<l by exact_mod_cast hil) hh]
      have lt : ((l:ℝ)*firstY a b x l i-x)/(l-1) < firstY a b x l i :=
        (div_lt_iff₀ (by linarith : (0:ℝ)<l-1)).mpr (by nlinarith)
      rw [jointY_succ,firstY_succ,max_eq_right hswitch,eq]
      apply add_lt_add_right
      apply mul_lt_mul_of_pos_left _ hh
      apply lt_of_lt_of_le _ (le_max_right _ _)
      rw [firstLine,ite_eq_right hi.ne']
      linarith [mul_lt_mul_of_pos_left lt hb]
    exact persist i hil lt
  have all : ∀ n ≤ l, i < n → jointY a b x l n < firstY a b x l n := by
    intro n
    induction n with
    | zero => omega
    | succ j ih =>
      intro hj hij
      by_cases e : i = j
      · subst j; exact base
      exact persist j hj (ih (by omega) (by omega))
  exact all l le_rfl hil

theorem first_beta_zero (a x : ℝ) (l n : ℕ) :
    firstY a 0 x l n = jointY a 0 x l n := by
  induction n with
  | zero => rfl
  | succ i ih => rw [firstY_succ,jointY_succ,ih]; simp [firstLine]

theorem first_example :
    firstY (1-(1-4/5)/(9/10)) (1/5) (8/9*(9/10)) 4 4 = 838883/1265625 := by
  norm_num [firstY,firstLine,max_def]

theorem first_cut (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvStart F Q (q * l + q - 1) l α) (hinv : RunInvCurvStart F Q l β)
    (hηempty : RunSuperadd F Q (q * l) l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l)
    (hl : 1 < l) (hx : 0 < γ*η) (hx1 : γ*η < 1) (hf : 0 < F O)
    (ht : F (runA Q l) = firstY (1-(1-α)/η) β (γ*η) l l * F O)
    (hline : γ*η ≤ 1-(1-(1-α)/η)*(γ*η/l)) :
    η ≤ 1-(1-(1-α)/η)*(γ*η/l) := by
  let a := 1-(1-α)/η
  let h := γ*η/l
  let z := 1-a*h
  have he := first_facts F Q O q l γ η α β hq hγ hγ1 hη1 hα1 hαη hβ0 hβ1 hF0 hmono
    hγrat hηrat hcurv hinv hηempty hQcard hQdisj hgreedy hO
  have H := he.2 hx hx1 hf ht
  have hlp : (0:ℝ)<l := by exact_mod_cast (show 0 < l by omega)
  have hqp : (0:ℝ)<q := by exact_mod_cast hq
  have hη : 0 ≤ η := by linarith
  have ho : 0 < l := by omega
  have Y1 : firstY a β (γ*η) l 1 = h := firstY_one _ _ _ _ hx1.le
  have Y2 : firstY a β (γ*η) l (1+1) = firstY a β (γ*η) l 1 +
      γ*η/l*(1-a*firstY a β (γ*η) l 1) := by
    rw [firstY_succ,Y1,firstLine,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    have hh : (l:ℝ)*h = γ*η := by dsimp [h]; field_simp
    rw [hh,sub_self,zero_div,mul_zero,sub_zero,max_eq_left hline]
  obtain ⟨_,_,e0,_⟩ := H 0 ho
  obtain ⟨f1,f2,e1,L⟩ := H 1 hl
  have k0 : (Kn Q O 0:ℝ) = q*l := by simp [Kn,runA,hO]
  have k1 := (L Y2).1
  have hk : (q:ℝ)<(q:ℝ)*l := lt_mul_of_one_lt_right hqp (by exact_mod_cast hl)
  have ed0 := e0 (by rw [k0];exact hk)
  have ed1 := e1 (by rw [k1];exact hk)
  have hd : Disjoint O (runA Q 1) := by
    have hc : (O \ runA Q 1).card = O.card := by
      rw [hO]; apply Nat.cast_injective (R := ℝ); push_cast; exact k1
    have eq := eq_of_subset_of_card_le (show O \ runA Q 1 ⊆ O from sdiff_subset) hc.ge
    exact disjoint_left.mpr fun a ha => (mem_sdiff.mp (show a ∈ O \ runA Q 1 by rw [eq]; exact ha)).2
  have B := fun i hi => round_basic_run F Q O q l γ η hq hγ hF0 hmono hγrat hηrat hQcard hQdisj
    hgreedy hO i hi
  have j0 : runA Q 0 = ∅ := rfl
  have j1 : runA Q 1 = Q 0 := by rw [runA_succ,j0,empty_union]
  have s0 : η * ∑ a ∈ Q 0, gain F ∅ a = F (Q 0) := by
    have b := hηrat 0 ho
    rw [j0,empty_union,hF0,sub_zero] at b
    rw [j1,j0,hF0,sub_zero] at ed0
    have m : ∑ _a ∈ Q 0, mm F Q 0 ≤ ∑ a ∈ Q 0, gain F ∅ a :=
      sum_le_sum fun a ha => mm_le F Q 0 a ha
    rw [sum_const,nsmul_eq_mul,hQcard 0 ho] at m
    exact le_antisymm b (by linarith only [ed0,mul_le_mul_of_nonneg_left m hη])
  have hy : η * (∑ a ∈ O, gain F ∅ a) ≤ ∑ a ∈ O, gain F (runA Q 1) a := by
    rw [mul_sum]
    apply sum_le_sum
    intro a ha
    have hn := disjoint_left.mp hd ha
    rw [j1] at hn ⊢
    have h := hηempty 0 ho (insert a (Q 0)) (by simp [runA]) (by
      rw [j0,sdiff_empty,card_insert_of_notMem hn,hQcard 0 ho]
      exact Nat.succ_le_of_lt (lt_mul_of_one_lt_right hq hl))
    rw [hF0,empty_union,sub_zero,sum_insert hn,mul_add,s0] at h
    change η * gain F ∅ a ≤ F (insert a (Q 0)) - F (Q 0)
    linarith
  have gr := greedy_sum F Q O 1 (hQdisj 1 hl) (hgreedy 1 hl)
    (by rw [← card_pos,hQcard 1 hl]; exact hq)
  have eq : O \ runA Q 1 = O := sdiff_eq_self_of_disjoint hd
  rw [eq] at gr
  have kk := Kn_succ Q O 1 (hQdisj 1 hl)
  have kkc : (Kn Q O 1 : ℝ) = (Kn Q O (1+1) : ℝ) + sn Q O 1 := by exact_mod_cast kk
  rw [k1] at kkc
  rw [show (Kn Q O (1+1):ℝ) = (q:ℝ)*l-sn Q O 1 by linarith only [kkc]] at gr
  have hg := hγrat 0 ho O (by simp [runA]) hO.le
  rw [j0,empty_union,hF0,sub_zero] at hg
  obtain ⟨b,b',_⟩ := B 1 hl
  have up : η*(η*(γ*F O)) ≤ η*((q:ℝ)*l)*mm F Q 1 := by
    have u := (mul_le_mul_of_nonneg_left hg hη).trans (hy.trans gr)
    linarith only [mul_le_mul_of_nonneg_left u hη,b,mul_le_mul_of_nonneg_left b' hη,ed1]
  change F (runA Q 1) = firstY a β (γ*η) l 1 * F O at f1
  change F (runA Q (1+1)) = firstY a β (γ*η) l (1+1) * F O at f2
  rw [Y2,Y1] at f2
  rw [Y1] at f1
  have e : η*q*mm F Q 1 = h*z*F O := by
    dsimp [z,h] at f1 f2 ⊢; linarith only [f1,f2,ed1]
  have hle : (l:ℝ)*h = γ*η := by dsimp [h]; field_simp
  change η ≤ z
  apply le_of_mul_le_mul_right _ (mul_pos hx hf)
  have e' := congrArg (fun v : ℝ => (l:ℝ)*v) e
  have e'' := congrArg (fun v : ℝ => v*z*F O) hle
  linarith only [up,e',e'']

/-- A necessary global cut for equality in the baseline, including the case of
two rounds. Only the empty-base ratio on a batch and one further item is used. -/
theorem baseline_cut (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V) (q l : ℕ)
    (γ η α β : ℝ) (hq : 0 < q) (hγ : 0 < γ) (hγ1 : γ ≤ 1) (hη1 : η ≤ 1)
    (hα1 : α ≤ 1) (hαη : 1 - α ≤ η) (hβ0 : 0 ≤ β) (hβ1 : β ≤ 1)
    (hF0 : F ∅ = 0) (hmono : ∀ S T, S ⊆ T → F S ≤ F T)
    (hγrat : RunSubmodRatio F Q (q * l) l γ) (hηrat : RunSupermodRatio F Q l η)
    (hcurv : RunCurvStart F Q (q * l + q - 1) l α) (hinv : RunInvCurvStart F Q l β)
    (hηempty : RunSuperadd F Q (q * l) l η)
    (hQcard : ∀ i < l, (Q i).card = q) (hQdisj : ∀ i < l, Disjoint (Q i) (runA Q i))
    (hgreedy : ∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
      gain F (runA Q i) b ≤ gain F (runA Q i) a)
    (hO : O.card = q * l)
    (hl : 1 < l) (hx : 0 < γ*η) (hx1 : γ*η < 1) (hf : 0 < F O)
    (hb : 0 < β)
    (ht : F (runA Q l) = jointY (1-(1-α)/η) β (γ*η) l l * F O) :
    η ≤ 1-(1-(1-α)/η)*(γ*η/l) := by
  obtain ⟨ha0,ha1,_⟩ := credit_a_facts α η hα1 hαη
  let a := 1-(1-α)/η
  let x := γ*η
  have fl := first_bound_run F Q O q l γ η α β hq hγ hγ1 hη1 hα1 hαη hβ0 hβ1
    hF0 hmono hγrat hηrat hcurv hinv hηempty hQcard hQdisj hgreedy hO
  have dom := first_dominates (l := l) ha0 ha1 hβ0 hβ1 hx.le hx1.le
  have eq : firstY a β x l l = jointY a β x l l := by
    apply le_antisymm _ (dom l le_rfl)
    exact le_of_mul_le_mul_right (fl.trans ht.le) hf
  apply first_cut F Q O q l γ η α β hq hγ hγ1 hη1 hα1 hαη hβ0 hβ1 hF0 hmono
    hγrat hηrat hcurv hinv hηempty hQcard hQdisj hgreedy hO hl hx hx1 hf (ht.trans (congrArg (fun z => z * F O) eq.symm))
  change x ≤ 1-a*(x/l)
  by_contra! h
  have hl' : (1:ℝ) < l := by exact_mod_cast hl
  have hp : (0:ℝ)<l := by linarith
  have hh : 0 < x/l := div_pos hx hp
  have h1 : x/l < 1 := (div_lt_one hp).mpr (by linarith)
  have hh1 : firstY a β x l 1 = x/l := firstY_one _ _ _ _ hx1.le
  have hj1 : jointY a β x l 1 = x/l := by simp [jointY,max_eq_left (show x ≤ 1 from hx1.le)]
  have base : jointY a β x l 2 < firstY a β x l 2 := by
    rw [jointY_succ,firstY_succ,hh1,hj1,firstLine,ite_eq_right (by decide : (1:ℕ) ≠ 0)]
    rw [show (l:ℝ)*(x/l) = x by field_simp,sub_self,zero_div,mul_zero,sub_zero]
    apply add_lt_add_right
    apply mul_lt_mul_of_pos_left _ hh
    exact lt_of_lt_of_le (max_lt h (sub_lt_self _ (mul_pos hb hh))) (le_max_right _ _)
  have strict : ∀ j ≤ l, 2 ≤ j → jointY a β x l j < firstY a β x l j := by
    intro j
    induction j with
    | zero => omega
    | succ j ih =>
      intro hj h2
      by_cases e : j = 1
      · subst j; exact base
      have lt := ih (by omega) (by omega)
      have s := (first_compare_step (l := l) hj ha0 ha1 hβ0 hβ1 hx.le hx1.le).resolve_right (not_lt.mpr lt.le)
      have p := mul_pos (sub_pos.mpr h1) (sub_pos.mpr lt)
      exact sub_pos.mp (p.trans_le s)
  exact (strict l le_rfl hl).ne eq.symm

end WeaklyModularCurvature
