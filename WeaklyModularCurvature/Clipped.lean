import WeaklyModularCurvature.JointTight
import WeaklyModularCurvature.First

/-! # Attaining instances with clipped block discounts -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Clipped
open JT
variable {V : Type} [DecidableEq V]

structure Data (V : Type) [DecidableEq V] (q l : ℕ) (g r c β : ℝ) where
  O : Finset V
  Q : ℕ → Finset V
  b : ℝ
  p : ℝ
  d : ℝ
  w : ℕ → ℝ
  u : ℕ → ℝ
  hg : 0 < g
  hg1 : g ≤ 1
  hr : 0 < r
  hr1 : r ≤ 1
  hc : 0 ≤ c
  hcb : c ≤ b
  hbr : b ≤ r
  hb0 : 0 ≤ β
  hbeta : β ≤ 1
  hp : 0 < p
  hpd : p ≤ d
  hinv : (1-β)*d ≤ p
  norm : p * (q*l : ℕ) = g
  last : d * (q*l : ℕ) + (p-d) = 1
  full : b * q + (1-b) = r * q
  hq : 0 < q
  hl : 0 < l
  co : O.card = q * l
  cq : ∀ i < l, (Q i).card = q
  dis : ∀ i < l, Disjoint O (Q i)
  sep : ∀ i < l, ∀ j < l, i ≠ j → Disjoint (Q i) (Q j)
  uw : ∀ i < l, 0 ≤ u i ∧ u i ≤ p * w i
  w0 : w 0 = 1
  wl : c ≤ w l
  diff : ∀ i < l, w i - w (i+1) = u i * (r*q-c*q)

namespace Data
variable {q l : ℕ} {g r c β : ℝ} (D : Data V q l g r c β)

def H (S : Finset V) := D.d * cnt D.O S + if cnt D.O S = 0 then 0 else D.p - D.d
def C (S : Finset V) := ∑ i ∈ range l, D.u i * (block (D.Q i) D.b S - c * cnt (D.Q i) S)
def B (S : Finset V) := ∑ i ∈ range l, D.p * D.w i * block (D.Q i) D.b S
def fixed (t : ℝ) (S : Finset V) := D.B S - t * D.C S
def f (S : Finset V) := D.B S + (1-D.C S)*D.H S

lemma hb : 0 ≤ D.b := D.hc.trans D.hcb
lemma hb1 : D.b ≤ 1 := D.hbr.trans D.hr1
lemma hd : 0 ≤ D.d := D.hp.le.trans D.hpd
lemma hO : D.H D.O = 1 := by
  have hk : (0:ℝ) < (q*l:ℕ) := by exact_mod_cast Nat.mul_pos D.hq D.hl
  rw [H,cnt_full _ _ (Subset.refl _),D.co,ite_eq_right hk.ne',D.last]
lemma Hb (S : Finset V) : 0 ≤ D.H S ∧ D.H S ≤ 1 := by
  have ht := cnt_le D.O S
  rw [D.co] at ht
  rw [H]
  split
  next he => simp [he]
  next he =>
    have h : 1 ≤ cnt D.O S := by
      unfold cnt at *
      exact_mod_cast (show 1 ≤ (S ∩ D.O).card by
        have : (S ∩ D.O).card ≠ 0 := by exact_mod_cast he
        omega)
    constructor <;> linarith [D.hp,D.last,mul_le_mul_of_nonneg_left ht D.hd,
      mul_le_mul_of_nonneg_left h D.hd]

lemma row_gain (S : Finset V) {a : V} (ha : a ∉ S) :
    gain D.H S a = (if cnt D.O S = 0 then D.p else D.d) * gain (cnt D.O) S a := by
  have e := cnt_gain D.O S a ha
  rw [e]; unfold gain at e
  unfold gain H
  split at e
  next h =>
    rw [ite_eq_left h,ite_eq_right (show cnt D.O (insert a S) ≠ 0 by linarith [cnt_nonneg D.O S])]
    split <;> linarith [congrArg (fun u : ℝ => D.d*u) e]
  next h =>
    rw [ite_eq_right h,sub_eq_zero.mp e]; ring

lemma row_ratio (S T : Finset V) (h : Disjoint S T) :
    let u := D.H (S∪T)-D.H S
    let m := ∑ a ∈ T, gain D.H S a
    0 ≤ m ∧ g*u ≤ m ∧ m ≤ u := by
  dsimp only
  rw [sum_congr rfl (fun a ha => D.row_gain S (disjoint_right.mp h ha)), ← mul_sum,cnt_sum D.O h]
  unfold H
  rw [cnt_add D.O h]
  have hm := cnt_nonneg D.O S
  have hn := cnt_nonneg D.O T
  by_cases hz : cnt D.O S = 0
  · rw [hz]
    by_cases ht : cnt D.O T = 0
    · simp [ht]
    have ht1 : 1 ≤ cnt D.O T := by
      have hne : (T ∩ D.O).card ≠ 0 := by unfold cnt at ht; exact_mod_cast ht
      unfold cnt; exact_mod_cast (show 1 ≤ (T ∩ D.O).card by omega)
    have hc := cnt_le D.O T
    rw [D.co] at hc
    have hk : (0:ℝ) < (q*l:ℕ) := by exact_mod_cast Nat.mul_pos D.hq D.hl
    have hd : 0 ≤ g*D.d-D.p := by
      apply nonneg_of_mul_nonneg_left _ hk
      linarith [D.norm,congrArg (fun u : ℝ => g*u) D.last,mul_nonneg D.hg.le (sub_nonneg.mpr D.hpd)]
    simp [ht]
    refine ⟨mul_nonneg D.hp.le hn,?_,?_⟩
    · linarith [mul_le_mul_of_nonneg_left hc hd,D.norm,congrArg (fun u : ℝ => g*u) D.last]
    · nlinarith [mul_nonneg (sub_nonneg.mpr D.hpd) (sub_nonneg.mpr ht1)]
  · have hnz : cnt D.O S + cnt D.O T ≠ 0 :=
      ne_of_gt (add_pos_of_pos_of_nonneg (lt_of_le_of_ne hm (Ne.symm hz)) hn)
    simp only [ite_eq_right hz,ite_eq_right hnz]
    have n := mul_nonneg D.hd hn
    exact ⟨n,by linarith [mul_le_of_le_one_left n D.hg1],by ring_nf; exact le_rfl⟩

lemma Cmono {S T : Finset V} (h : S ⊆ T) : D.C S ≤ D.C T := by
  apply sum_le_sum
  intro i hi
  apply mul_le_mul_of_nonneg_left _ (D.uw i (mem_range.mp hi)).1
  have h1 := cnt_mono (D.Q i) h
  have h2 := mul_nonneg (sub_nonneg.mpr D.hcb) (sub_nonneg.mpr h1)
  have h3 := cnt_nonneg (D.Q i) S
  unfold block shape
  split_ifs <;> first | linarith [D.hb1] | grind

lemma done_block (i : ℕ) (hi : i < l) (S : Finset V) (h : D.Q i ⊆ S) :
    block (D.Q i) D.b S = r * q := by
  have hp : (q : ℝ) ≠ 0 := by exact_mod_cast D.hq.ne'
  rw [block, cnt_full _ _ h, D.cq i hi, shape, ite_eq_right hp, D.full]

lemma mem_run (a : V) (i : ℕ) :
    a ∈ runA D.Q i ↔ ∃ j < i, a ∈ D.Q j := by
  induction i with
  | zero => simp [runA]
  | succ i ih =>
    rw [runA_succ, mem_union, ih]
    constructor
    · rintro (⟨j, hj, ha⟩ | ha)
      · exact ⟨j, by omega, ha⟩
      · exact ⟨i, by omega, ha⟩
    · rintro ⟨j, hj, ha⟩
      by_cases h : j = i
      · exact Or.inr (h ▸ ha)
      · exact Or.inl ⟨j, by omega, ha⟩

lemma future {i j : ℕ} (hij : i ≤ j) (hj : j < l) : Disjoint (runA D.Q i) (D.Q j) := by
  apply disjoint_left.mpr
  intro a ha
  obtain ⟨k, hk, h⟩ := (D.mem_run a i).mp ha
  exact disjoint_left.mp (D.sep k (by omega) j hj (by omega)) h

lemma no_rows (i : ℕ) (hi : i ≤ l) : Disjoint (runA D.Q i) D.O := by
  apply disjoint_left.mpr
  intro a ha
  obtain ⟨j, hj, h⟩ := (D.mem_run a i).mp ha
  exact disjoint_right.mp (D.dis j (by omega)) h

lemma sum_run (c : ℕ → ℝ) (i : ℕ) (hi : i ≤ l) :
    ∑ j ∈ range l, c j * block (D.Q j) D.b (runA D.Q i) =
    ∑ j ∈ range i, c j * (r * q) := by
  rw [← sum_subset (range_mono hi) (f := fun j => c j * block (D.Q j) D.b (runA D.Q i)) ?_]
  · apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    rw [D.done_block j (by omega) _ (fun a ha => (D.mem_run a i).mpr ⟨j, h, ha⟩)]
  · intro j hj hn
    have h := D.future (le_of_not_gt (mt mem_range.mpr hn)) (mem_range.mp hj)
    simp [block, cnt_empty _ _ h, shape]


lemma Crun (i : ℕ) (hi : i ≤ l) : D.C (runA D.Q i) = 1-D.w i := by
  unfold C
  rw [← sum_subset (range_mono hi) (f := fun j => D.u j *
    (block (D.Q j) D.b (runA D.Q i) - c*cnt (D.Q j) (runA D.Q i))) ?_]
  · rw [← D.w0,← sum_range_sub' D.w]
    apply sum_congr rfl
    intro j hj
    have h := mem_range.mp hj
    have sub : D.Q j ⊆ runA D.Q i := fun a ha => (D.mem_run a i).mpr ⟨j,h,ha⟩
    rw [D.done_block j (by omega) _ sub,cnt_full _ _ sub,D.cq j (by omega),D.diff j (by omega)]
  · intro j hj hn
    have h := D.future (le_of_not_gt (mt mem_range.mpr hn)) (mem_range.mp hj)
    simp [block,cnt_empty _ _ h,shape]

lemma Cb (S : Finset V) : 0 ≤ D.C S ∧ D.C S ≤ 1-D.w l := by
  constructor
  · have h := D.Cmono (empty_subset S)
    simpa [C,cnt,block,shape] using h
  · have h : D.C S ≤ D.C (runA D.Q l) := by
      apply sum_le_sum
      intro i hi
      have h : D.Q i ⊆ runA D.Q l := fun a ha => (D.mem_run a l).mpr ⟨i,mem_range.mp hi,ha⟩
      have he : cnt (D.Q i) (S ∪ runA D.Q l) = cnt (D.Q i) (runA D.Q l) := by
        rw [cnt_full _ _ h,cnt_full _ _ (h.trans subset_union_right)]
      apply mul_le_mul_of_nonneg_left _ (D.uw i (mem_range.mp hi)).1
      have h1 := cnt_mono (D.Q i) (subset_union_left (s₁ := S) (s₂ := runA D.Q l))
      rw [he] at h1
      have h2 := mul_nonneg (sub_nonneg.mpr D.hcb) (sub_nonneg.mpr h1)
      have h3 := cnt_nonneg (D.Q i) S
      unfold block shape
      split_ifs <;> first | linarith [D.hb1] | grind
    rw [D.Crun l le_rfl] at h
    linarith [D.wl]

lemma fixed_eq (t : ℝ) (S : Finset V) :
    D.fixed t S = ∑ i ∈ range l, ((D.p*D.w i-t*D.u i)*block (D.Q i) D.b S +
      t*D.u i*c*cnt (D.Q i) S) := by
  unfold fixed B C
  rw [mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intros; ring

lemma fixed_gain (t : ℝ) (S : Finset V) (a : V) :
    gain (D.fixed t) S a = ∑ i ∈ range l, ((D.p*D.w i-t*D.u i)*gain (block (D.Q i) D.b) S a +
      t*D.u i*c*gain (cnt (D.Q i)) S a) := by
  rw [gain,D.fixed_eq,D.fixed_eq,← sum_sub_distrib]
  apply sum_congr rfl
  intros; unfold gain; ring

lemma fg (S : Finset V) {a : V} (ha : a ∉ S) :
    gain D.f S a = (1-D.C S)*gain D.H S a + gain (D.fixed (D.H S)) S a := by
  by_cases h : a ∈ D.O
  · have he : D.C (insert a S) = D.C S := by
      apply sum_congr rfl
      intro i hi
      have h1 := disjoint_left.mp (D.dis i (mem_range.mp hi)) h
      have e := cnt_gain (D.Q i) S a ha
      rw [ite_eq_right h1,gain,sub_eq_zero] at e
      simp [block,e]
    unfold gain f fixed; rw [he]; ring
  have e := D.row_gain S ha
  rw [cnt_gain _ _ _ ha,ite_eq_right h,mul_zero,gain,sub_eq_zero] at e
  unfold gain f fixed; rw [e]; ring

lemma fixed_ratio {t : ℝ} (ht : 0 ≤ t) (ht1 : t ≤ 1) (S T : Finset V) (h : Disjoint S T) :
    let v := D.fixed t (S∪T)-D.fixed t S
    let m := ∑ a ∈ T, gain (D.fixed t) S a
    0 ≤ m ∧ r*m ≤ v ∧ v ≤ m := by
  dsimp only
  rw [D.fixed_eq,D.fixed_eq,← sum_sub_distrib,sum_congr rfl (fun a _ => D.fixed_gain t S a),
    sum_comm,mul_sum]
  have aux : ∀ i < l, 0 ≤ D.p*D.w i-t*D.u i ∧ 0 ≤ t*D.u i*c := by
    intro i hi
    obtain ⟨hn,hu⟩ := D.uw i hi
    exact ⟨sub_nonneg.mpr ((mul_le_of_le_one_left hn ht1).trans hu),
      mul_nonneg (mul_nonneg ht hn) D.hc⟩
  refine ⟨sum_nonneg ?_,sum_le_sum ?_,sum_le_sum ?_⟩
  · intro i hi
    obtain ⟨h1,h2⟩ := aux i (mem_range.mp hi)
    apply sum_nonneg
    intro a ha
    have hn := disjoint_right.mp h ha
    rw [block_gain _ _ _ _ hn,cnt_gain _ _ _ hn]
    have hs : 0 ≤ step D.b (cnt (D.Q i) S) := by unfold step; split <;> linarith [D.hb]
    split <;> positivity
  · intro i hi
    have hi' := mem_range.mp hi
    obtain ⟨h1,h2⟩ := aux i hi'
    rw [sum_add_distrib,← mul_sum,← mul_sum,cnt_sum _ h,cnt_add _ h]
    have h3 := block_ratio (D.Q i) D.b r D.hb D.hr1 D.hbr
      (by rw [D.cq i hi']; exact D.full) S T h
    linarith only [mul_le_mul_of_nonneg_left h3 h1,
      mul_le_of_le_one_left (mul_nonneg h2 (cnt_nonneg (D.Q i) T)) D.hr1]
  · intro i hi
    obtain ⟨h1,h2⟩ := aux i (mem_range.mp hi)
    rw [sum_add_distrib,← mul_sum,← mul_sum,cnt_sum _ h,cnt_add _ h]
    have hd : WeaklyDRSubmodular (block (D.Q i) D.b) 1 := by
      intro X Y j hxy hj; rw [one_mul]; exact block_dr _ D.hb1 hxy hj
    have h3 := submodRatio_of_DR _ _ hd T.card S T h le_rfl
    linarith only [mul_le_mul_of_nonneg_left h3 h1]

lemma ratios (S T : Finset V) (h : Disjoint S T) :
    0 ≤ D.f (S∪T)-D.f S ∧
    g*(D.f (S∪T)-D.f S) ≤ ∑ a ∈ T, gain D.f S a ∧
    (r ≤ D.w l → r*(∑ a ∈ T, gain D.f S a) ≤ D.f (S∪T)-D.f S) := by
  obtain ⟨hm,hu,hv⟩ := D.row_ratio S T h
  obtain ⟨hm',hu',hv'⟩ := D.fixed_ratio (D.Hb S).1 (D.Hb S).2 S T h
  have h1 := D.Cmono (subset_union_left (s₁ := S) (s₂ := T))
  have h2 := (D.Cb (S∪T)).2
  have h3 := (D.Cb S).1
  have hs : 0 ≤ 1-D.C (S∪T) := by linarith [D.hc,D.wl]
  have er : D.f (S∪T)-D.f S = (1-D.C (S∪T))*(D.H (S∪T)-D.H S) +
      (D.fixed (D.H S) (S∪T)-D.fixed (D.H S) S) := by unfold f fixed; ring
  rw [er,sum_congr rfl (fun a ha => D.fg S (disjoint_right.mp h ha)),sum_add_distrib,← mul_sum]
  have hpos := (mul_nonneg D.hr.le hm').trans hu'
  refine ⟨add_nonneg (mul_nonneg hs (hm.trans hv)) hpos,?_,?_⟩
  · linarith only [mul_le_mul_of_nonneg_left hu hs,
      mul_le_mul_of_nonneg_right (sub_le_sub_left h1 1) hm,
      mul_le_of_le_one_left hpos D.hg1,hv']
  · intro hlower
    have hw : r*(1-D.C S) ≤ 1-D.C (S∪T) := by nlinarith [D.hr]
    linarith only [mul_le_mul_of_nonneg_right hw hm,mul_le_mul_of_nonneg_left hv hs,hu']

lemma mono (S T : Finset V) (h : S ⊆ T) : D.f S ≤ D.f T := by
  have h1 := (D.ratios S (T \ S) disjoint_sdiff).1
  rw [union_sdiff_self_eq_union,union_eq_right.mpr h] at h1
  exact sub_nonneg.mp h1

def val (S : Finset V) (i : ℕ) :=
  (D.p*D.w i-D.H S*D.u i)*step D.b (cnt (D.Q i) S) + D.H S*D.u i*c

lemma gain_formula (S : Finset V) {a : V} (ha : a ∉ S) :
    gain D.f S a = (1-D.C S)*((if cnt D.O S = 0 then D.p else D.d) *
      (if a ∈ D.O then 1 else 0)) +
      ∑ i ∈ range l, D.val S i * (if a ∈ D.Q i then 1 else 0) := by
  rw [D.fg S ha,D.row_gain S ha,cnt_gain _ _ _ ha,D.fixed_gain]
  congr 1
  apply sum_congr rfl
  intro i _
  rw [block_gain _ _ _ _ ha,cnt_gain _ _ _ ha,val]
  ring

lemma val_bounds {S T : Finset V} (h : S ⊆ T) (i : ℕ) (hi : i < l) :
    c*(D.p*D.w i) ≤ D.val T i ∧ D.val T i ≤ D.val S i ∧ D.val S i ≤ D.p*D.w i := by
  have h1 : D.H S ≤ D.H T := by
    have e := D.row_ratio S (T \ S) disjoint_sdiff
    rw [union_sdiff_self_eq_union,union_eq_right.mpr h] at e
    exact sub_nonneg.mp (e.1.trans e.2.2)
  have h2 : c ≤ step D.b (cnt (D.Q i) T) := by unfold step; split <;> linarith [D.hcb,D.hb1]
  have h3 : step D.b (cnt (D.Q i) T) ≤ step D.b (cnt (D.Q i) S) := by
    have h4 := cnt_mono (D.Q i) h
    unfold step
    split_ifs <;> first | linarith [D.hb1] | grind [cnt_nonneg]
  have h4 : step D.b (cnt (D.Q i) S) ≤ 1 := by unfold step; split <;> linarith [D.hb1]
  obtain ⟨hu,hw⟩ := D.uw i hi
  have h5 : 0 ≤ D.p*D.w i-D.H T*D.u i :=
    sub_nonneg.mpr ((mul_le_of_le_one_left hu (D.Hb T).2).trans hw)
  have h6 : 0 ≤ D.p*D.w i-D.H S*D.u i :=
    sub_nonneg.mpr ((mul_le_of_le_one_left hu (D.Hb S).2).trans hw)
  unfold val
  refine ⟨?_,?_,?_⟩
  · linarith [mul_le_mul_of_nonneg_left h2 h5]
  · linarith only [mul_le_mul_of_nonneg_left h3 h6,
      mul_nonneg (mul_nonneg (sub_nonneg.mpr h1) hu) (sub_nonneg.mpr h2)]
  · linarith [mul_le_mul_of_nonneg_left h4 h6,
      mul_le_of_le_one_right (mul_nonneg (D.Hb S).1 hu) (D.hcb.trans D.hb1)]

lemma curvs (S T : Finset V) (a : V) (h : S ⊆ T) (ha : a ∉ T) :
    c * gain D.f S a ≤ gain D.f T a ∧ (1-β) * gain D.f T a ≤ gain D.f S a := by
  rw [D.gain_formula T ha,D.gain_formula S (fun e => ha (h e)),mul_add,mul_add,mul_sum,mul_sum]
  have hs := D.Cmono h
  have h1 := (D.Cb S).1
  have h2 := (D.Cb T).2
  have hp : 0 ≤ 1-D.C T := by linarith [D.hc,D.wl]
  have h3 : c * (1-D.C S) ≤ 1-D.C T := by nlinarith [D.wl,D.hc]
  have h4 : (if cnt D.O S = 0 then D.p else D.d) ≤ (if cnt D.O T = 0 then D.p else D.d) := by
    have ht := cnt_mono D.O h
    have hh := cnt_nonneg D.O S
    split_ifs <;> first | linarith [D.hpd] | grind
  have h5 : 0 ≤ (if cnt D.O S = 0 then D.p else D.d) := by split <;> linarith [D.hp,D.hd]
  have h6 : (1-β)*(if cnt D.O T = 0 then D.p else D.d) ≤ (if cnt D.O S = 0 then D.p else D.d) := by
    split_ifs <;> nlinarith [D.hinv,D.hpd,D.hd,D.hp,D.hb0]
  constructor <;> apply add_le_add
  · by_cases xx : a ∈ D.O <;> simp only [xx,↓reduceIte,mul_zero,mul_one] <;>
      linarith only [mul_le_mul_of_nonneg_right h3 h5,mul_le_mul_of_nonneg_left h4 hp]
  · apply sum_le_sum
    intro i hi
    obtain ⟨lo,_,up⟩ := D.val_bounds h i (mem_range.mp hi)
    split <;> simp only [mul_zero,mul_one] <;> linarith [mul_le_mul_of_nonneg_left up D.hc]
  · by_cases xx : a ∈ D.O <;> simp only [xx,↓reduceIte,mul_zero,mul_one] <;>
      linarith only [mul_le_mul_of_nonneg_left h6 hp,mul_le_mul_of_nonneg_right hs h5]
  · apply sum_le_sum
    intro i hi
    obtain ⟨lo,mid,_⟩ := D.val_bounds h i (mem_range.mp hi)
    obtain ⟨hu,hw⟩ := D.uw i (mem_range.mp hi)
    have hpos := (mul_nonneg D.hc (hu.trans hw)).trans lo
    split <;> simp only [mul_zero,mul_one] <;> linarith [mul_nonneg D.hb0 hpos]

lemma hit_gain {a : V} {i j : ℕ} (hij : i ≤ j) (hj : j < l) (ha : a ∈ D.Q j) :
    gain D.f (runA D.Q i) a = D.p*D.w j := by
  have hn := disjoint_right.mp (D.future hij hj) ha
  have hO := disjoint_right.mp (D.dis j hj) ha
  rw [D.gain_formula _ hn,ite_eq_right hO,mul_zero,mul_zero,zero_add,
    sum_eq_single_of_mem j (mem_range.mpr hj)]
  · simp [ha,val,H,cnt_empty _ _ (D.no_rows i (by omega)),cnt_empty _ _ (D.future hij hj),step]
  · intro k hk hkj
    have hm := disjoint_right.mp (D.sep k (mem_range.mp hk) j hj hkj) ha
    simp [hm]

lemma marginal_le {i : ℕ} (hi : i < l) {a : V} (ha : a ∉ runA D.Q i) :
    gain D.f (runA D.Q i) a ≤ D.p*D.w i := by
  by_cases hm : ∃ j < l, a ∈ D.Q j
  · obtain ⟨j, hj, h⟩ := hm
    have hij : i ≤ j := le_of_not_gt fun h' => ha ((D.mem_run a i).mpr ⟨j, h', h⟩)
    rw [D.hit_gain hij hj h]
    have hsub : runA D.Q i ⊆ runA D.Q j := by
      intro a ha
      obtain ⟨k,hk,hm⟩ := (D.mem_run a i).mp ha
      exact (D.mem_run a j).mpr ⟨k,by omega,hm⟩
    have he := D.Cmono hsub
    rw [D.Crun i hi.le,D.Crun j hj.le] at he
    exact mul_le_mul_of_nonneg_left (by linarith) D.hp.le
  push Not at hm
  rw [D.gain_formula _ ha,sum_eq_zero (fun j hj => by simp [hm j (mem_range.mp hj)]),
      D.Crun i hi.le,cnt_empty _ _ (D.no_rows i hi.le)]
  obtain ⟨hn,hw⟩ := D.uw i hi
  simp only [↓reduceIte]
  split <;> linarith [hn.trans hw]

lemma f_zero : D.f ∅ = 0 := by simp [f,B,C,H,block,shape,cnt]
lemma goal_value : D.f D.O = 1 := by
  have h : D.C D.O = 0 := sum_eq_zero fun i hi => by
    simp [block,shape,cnt_empty _ _ (D.dis i (mem_range.mp hi))]
  have hb : D.B D.O = 0 := sum_eq_zero fun i hi => by
    simp [block,shape,cnt_empty _ _ (D.dis i (mem_range.mp hi))]
  simp [f,h,hb,D.hO]

lemma optimal (T : Finset V) (h : T.card ≤ q*l) : D.f T ≤ D.f D.O := by
  have a := (D.ratios ∅ T (disjoint_empty_left _)).2.1
  rw [empty_union,D.f_zero,sub_zero] at a
  rw [D.goal_value]
  apply le_of_mul_le_mul_left _ D.hg
  calc
    _ ≤ _ := a
    _ ≤ ∑ _j ∈ T, D.p := by
      refine sum_le_sum fun j _ => ?_
      have hh := D.marginal_le D.hl (a := j) (by simp [runA])
      simpa [runA,D.w0] using hh
    _ ≤ _ := by
      rw [sum_const,nsmul_eq_mul,mul_one,mul_comm]
      exact (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr h) D.hp.le).trans D.norm.le

lemma attained (y : ℕ → ℝ) (h0 : y 0 = 0)
    (hy : ∀ i < l, y (i+1) = y i + (g*r/l)*D.w i) (i : ℕ) (hi : i ≤ l) :
    D.f (runA D.Q i) = y i := by
  have H0 : D.H (runA D.Q i) = 0 := by simp [H,cnt_empty _ _ (D.no_rows i hi)]
  rw [f,H0,mul_zero,add_zero,B,D.sum_run _ i hi]
  have e : D.p*(q:ℝ) = g/l := by
    have hl : (0:ℝ) < l := by exact_mod_cast D.hl
    have nn := D.norm
    push_cast at nn
    rw [eq_div_iff hl.ne']; linarith
  clear H0
  induction i with
  | zero => simp [h0]
  | succ i ih =>
    rw [sum_range_succ,ih (by omega),hy i hi]
    linear_combination r * D.w i * e

end Data

variable {q l : ℕ} {g r c β : ℝ}

def rate (a r : ℝ) (y : ℕ → ℝ) (i : ℕ) := max (1-a*y i) r

lemma discount {a r h : ℝ} {y : ℕ → ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (hh : 0 ≤ h)
    (i : ℕ) (he : y (i+1) = y i + h * rate a r y i) :
    0 ≤ rate a r y i - rate a r y (i+1) ∧
    rate a r y i - rate a r y (i+1) ≤ a*h*rate a r y i := by
  have hn : 0 ≤ rate a r y i := hr.trans (le_max_right _ _)
  have hy : y i ≤ y (i+1) := by linarith [mul_nonneg hh hn]
  constructor
  · exact sub_nonneg.mpr (max_le_max (sub_le_sub_left (mul_le_mul_of_nonneg_left hy ha) _) le_rfl)
  have lb : 1-a*y (i+1) ≤ rate a r y (i+1) := le_max_left _ _
  have lr : r ≤ rate a r y (i+1) := le_max_right _ _
  rcases le_total r (1-a*y i) with e|e
  · have e1 : rate a r y i = 1-a*y i := max_eq_left e
    linarith [congrArg (fun t : ℝ => a*t) he]
  have e1 : rate a r y i = r := max_eq_right e
  linarith [mul_nonneg (mul_nonneg ha hh) hn]

def make (hq : 2 ≤ q) (hl : 0 < l) (hg : 0 < g) (hg1 : g ≤ 1) (hr : 0 < r)
    (hr1 : r ≤ 1) (hc : 0 ≤ c) (hf : c*(q-1:ℝ) ≤ r*q-1)
    (hb : 0 ≤ β) (hb1 : β ≤ 1) (hfloor : (q*l:ℕ)*(1-β) ≤ g*((q*l:ℕ)-β))
    (y : ℕ → ℝ) (h0 : y 0 = 0)
    (hy : ∀ i < l, y (i+1) = y i + g*r/l * rate (1-c/r) r y i) :
    Data (Item q l) q l g r c β := by
  let k : ℝ := ↑(q*l:ℕ)
  have hk : 2 ≤ k := by
    have : 2 ≤ q*l := le_trans hq (Nat.le_mul_of_pos_right q hl)
    dsimp [k]; exact_mod_cast this
  have hk0 : 0 < k := by linarith
  have hk1 : 0 < k-1 := by linarith
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hqp : (0:ℝ) < q := by linarith
  have hlp : (0:ℝ) < l := by exact_mod_cast hl
  have hcr : c ≤ r := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q-1 by linarith)
    linarith
  let p := g/k
  have hp : 0 < p := div_pos hg hk0
  have hpk : p*k = g := div_mul_cancel₀ _ hk0.ne'
  let w := rate (1-c/r) r y
  have hδ : ∀ i < l, 0 ≤ w i-w (i+1) ∧ w i-w (i+1) ≤ (p*w i)*(r*q-c*q) := by
    intro i hi
    have ha : 0 ≤ 1-c/r := sub_nonneg.mpr ((div_le_one hr).mpr hcr)
    have ee : (p*w i)*(r*q-c*q) = (1-c/r)*(g*r/l)*w i := by
      dsimp [p,k]; push_cast; field_simp
    rw [ee]
    exact discount ha hr.le (div_nonneg (mul_nonneg hg.le hr.le) hlp.le) i (hy i hi)
  have he : 0 ≤ r*q-c*q := sub_nonneg.mpr (mul_le_mul_of_nonneg_right hcr hqp.le)
  refine {
    O := rows q l
    Q := batch q l
    b := (r*q-1)/(q-1:ℝ)
    p := p
    d := (1-p)/(k-1)
    w := w
    u := fun i => (w i-w (i+1))/(r*q-c*q)
    hg := hg
    hg1 := hg1
    hr := hr
    hr1 := hr1
    hc := hc
    hcb := (le_div_iff₀ (by linarith : (0:ℝ) < q-1)).mpr hf
    hbr := (div_le_iff₀ (by linarith : (0:ℝ) < q-1)).mpr (by linarith)
    hb0 := hb
    hbeta := hb1
    hp := hp
    hpd := (le_div_iff₀ hk1).mpr (by linarith)
    hinv := ?_
    norm := hpk
    last := ?_
    full := ?_
    hq := by omega
    hl := hl
    co := rows_card q l
    cq := ?_
    dis := ?_
    sep := ?_
    uw := ?_
    w0 := by simp [w, rate,h0,max_eq_left hr1]
    wl := hcr.trans (le_max_right _ _)
    diff := ?_ }
  · rw [← mul_div_assoc,div_le_iff₀ hk1]
    apply le_of_mul_le_mul_right _ hk0
    change k*(1-β) ≤ g*(k-β) at hfloor
    rw [← hpk] at hfloor
    linarith
  · change (1-p)/(k-1)*k+(p-(1-p)/(k-1))=1
    field_simp; ring
  · have hh : (q:ℝ)-1 ≠ 0 := by linarith
    field_simp; ring
  · intro i hi
    rw [batch, dite_eq_left hi, card_image_of_injective]
    · simp
    · intro a b h
      simpa using h
  · intro i hi
    apply disjoint_right.mpr
    intro x hx
    obtain ⟨a, rfl⟩ := (mem_batch hi x).mp hx
    simp [rows]
  · intro i hi j hj hn
    apply disjoint_left.mpr
    intro x hx hy
    obtain ⟨a, rfl⟩ := (mem_batch hi x).mp hx
    obtain ⟨b, he⟩ := (mem_batch hj _).mp hy
    have hji : (⟨j, hj⟩ : Fin l) = ⟨i, hi⟩ := congrArg Prod.fst (Sum.inl.inj (Sum.inr.inj he))
    exact hn (congrArg (fun x : Fin l => x.val) hji.symm)
  · intro i hi
    have hn : 0 ≤ w i := hr.le.trans (le_max_right _ _)
    obtain ⟨hx,hy'⟩ := hδ i hi
    refine ⟨div_nonneg hx he,?_⟩
    rcases he.eq_or_lt with e | e
    · rw [← e,div_zero]; exact mul_nonneg hp.le hn
    exact (div_le_iff₀ e).mpr hy'
  · intro i hi
    rcases he.eq_or_lt with e | e
    · obtain ⟨hx,hy'⟩ := hδ i hi
      rw [← e,mul_zero] at hy' ⊢
      linarith
    exact (div_mul_cancel₀ _ e.ne').symm

theorem attained_of_steps (hq : 2 ≤ q) (hl : 0 < l) (hg : 0 < g) (hg1 : g ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hf : c*(q-1:ℝ) ≤ r*q-1)
    (hb : 0 ≤ β) (hb1 : β ≤ 1) (hfloor : (q*l:ℕ)*(1-β) ≤ g*((q*l:ℕ)-β))
    (y : ℕ → ℝ) (h0 : y 0 = 0)
    (hy : ∀ i < l, y (i+1) = y i + g*r/l * rate (1-c/r) r y i) :
    ∃ (F : Finset (Item q l) → ℝ) (Q : ℕ → Finset (Item q l)) (O : Finset (Item q l)),
      NormalizedMonotone F ∧ WeaklyDRSubmodular F (1-β) ∧ WeaklyDRSupermodular F c ∧
      (∀ S T, Disjoint S T → g*(F (S∪T)-F S) ≤ ∑ a ∈ T, gain F S a) ∧
      SupermodRatioAll F r ∧ O.card = q*l ∧ F O = 1 ∧
      (∀ T : Finset (Item q l), T.card ≤ q*l → F T ≤ F O) ∧
      (∀ i < l, (Q i).card = q) ∧ (∀ i < l, Disjoint (Q i) (runA Q i)) ∧
      (∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) ∧
      (∀ i ≤ l, F (runA Q i) = y i) := by
  let D := make hq hl hg hg1 hr hr1 hc hf hb hb1 hfloor y h0 hy
  refine ⟨D.f,D.Q,D.O,⟨D.f_zero,D.mono⟩,fun S T a h ha => (D.curvs S T a h ha).2,
    fun S T a h ha => (D.curvs S T a h ha).1,fun S T h => (D.ratios S T h).2.1,
    fun S T h => (D.ratios S T h).2.2 (le_max_right _ _),D.co,D.goal_value,D.optimal,D.cq,
    fun i hi => (D.future le_rfl hi).symm,?_,D.attained y h0 hy⟩
  intro i hi a ha b hb _
  rw [D.hit_gain (le_refl i) hi ha]
  exact D.marginal_le hi hb

/-- Attainment for the whole submodular range and the geometric region. -/
theorem clipped_attained (hq : 2 ≤ q) (hl : 0 < l) (hg : 0 < g) (hg1 : g ≤ 1)
    (hr : 0 < r) (hr1 : r ≤ 1) (hc : 0 ≤ c) (hf : c*(q-1:ℝ) ≤ r*q-1)
    (hb : 0 ≤ β) (hb1 : β ≤ 1) (hfloor : (q*l:ℕ)*(1-β) ≤ g*((q*l:ℕ)-β))
    (regime : (β = 0 ∧ g = 1) ∨ r ≤ (1 - (1-c/r)*(g*r/l))^(l-1)) :
    ∃ (F : Finset (Item q l) → ℝ) (Q : ℕ → Finset (Item q l)) (O : Finset (Item q l)),
      NormalizedMonotone F ∧ WeaklyDRSubmodular F (1-β) ∧ WeaklyDRSupermodular F c ∧
      (∀ S T, Disjoint S T → g*(F (S∪T)-F S) ≤ ∑ a ∈ T, gain F S a) ∧
      SupermodRatioAll F r ∧ O.card = q*l ∧ F O = 1 ∧
      (∀ T : Finset (Item q l), T.card ≤ q*l → F T ≤ F O) ∧
      (∀ i < l, (Q i).card = q) ∧ (∀ i < l, Disjoint (Q i) (runA Q i)) ∧
      (∀ i < l, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i → b ∉ Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) ∧
      (∀ i ≤ l, F (runA Q i) = firstY (1-c/r) β (g*r) l i) := by
  let a := 1-c/r
  let y := firstY a β (g*r) l
  have hq2 : (2:ℝ) ≤ q := by exact_mod_cast hq
  have hcr : c ≤ r := by
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < q-1 by linarith)
    linarith
  have ha : 0 ≤ a := sub_nonneg.mpr ((div_le_one hr).mpr hcr)
  have ha1 : a ≤ 1 := sub_le_self _ (div_nonneg hc hr.le)
  have hx : g*r ≤ r := mul_le_of_le_one_left hr.le hg1
  have hx0 := mul_nonneg hg.le hr.le
  have hx1 := hx.trans hr1
  apply attained_of_steps hq hl hg hg1 hr hr1 hc hf hb hb1 hfloor _ rfl
  intro i hi
  change y (i+1) = y i + g*r/l * rate a r y i
  have recu : ∀ i, y (i+1) = y i + g*r/l * max (1-a*y i) (firstLine β (g*r) l i (y i)) :=
    fun _ => rfl
  rw [recu,rate]
  rcases regime with ⟨hbz,hg1'⟩|he
  · have eq : firstLine β (g*r) l i (y i) = r := by simp [firstLine,hbz,hg1']
    rw [eq]
  let z := 1-a*(g*r/l)
  have hl1 : (1:ℝ) ≤ l := by exact_mod_cast hl
  have hh : g*r/l ≤ 1 := (div_le_one (by linarith : (0:ℝ)<l)).mpr (by linarith)
  have hh0 := div_nonneg hx0 (Nat.cast_nonneg l)
  have hz0 : 0 ≤ z := sub_nonneg.mpr ((mul_le_of_le_one_left hh0 ha1).trans hh)
  have hz1 : z ≤ 1 := sub_le_self _ (mul_nonneg ha hh0)
  have bound : ∀ j < l, r ≤ z^j := fun j hj =>
    he.trans (pow_le_pow_of_le_one hz0 hz1 (show j ≤ l-1 by omega))
  have line : ∀ j < l, firstLine β (g*r) l j (y j) ≤ r :=
    fun j hj => (firstLine_bounds hj ha ha1 hb hx0 hx1).2.trans hx
  have eq : ∀ j < l, 1-a*y j = z^j := by
    intro j
    induction j with
    | zero => intro _; simp [y,firstY]
    | succ j ih =>
      intro hj
      have hj' : j < l := by omega
      rw [recu,ih hj',max_eq_left ((line j hj').trans (bound j hj')),pow_succ,← ih hj']
      dsimp [z]; ring
  rw [eq i hi,max_eq_left ((line i hi).trans (bound i hi)),max_eq_left (bound i hi)]

end WeaklyModularCurvature.Clipped
