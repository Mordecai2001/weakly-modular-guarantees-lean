import WeaklyModularCurvature.Panel
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset Completion JT

structure Base (V : Type) [DecidableEq V] (q l : ℕ) (g β : ℝ) where
  O : Finset V
  p : ℝ
  d : ℝ
  hp : 0 < p
  hpd : p ≤ d
  hinv : (1-β)*d ≤ p
  norm : p * (q*l : ℕ) = g
  last : d * (q*l : ℕ) + (p-d) = 1
  co : O.card = q*l
  hq : 0 < q
  hl : 0 < l
  hg : 0 < g
  hg1 : g ≤ 1
  hb0 : 0 ≤ β

namespace Base
variable {V : Type} [DecidableEq V] {q l : ℕ} {g β : ℝ} (D : Base V q l g β)

def H (S : Finset V) := D.d * cnt D.O S + if cnt D.O S = 0 then 0 else D.p - D.d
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


theorem valid : Valid D.H g 1 1 β := by
  have cur (S T) (a : V) (h : S ⊆ T) (ha : a ∉ T) :
      1*gain D.H S a ≤ gain D.H T a ∧ (1-β)*gain D.H T a ≤ gain D.H S a := by
    rw [D.row_gain T ha,D.row_gain S (fun t => ha (h t)),
      cnt_gain _ _ _ ha,cnt_gain _ _ _ (fun t => ha (h t))]
    have ht := cnt_mono D.O h
    have hh := cnt_nonneg D.O S
    by_cases ao : a ∈ D.O
    · simp only [ao,ite_true,mul_one,one_mul]
      constructor
      · split_ifs <;> first | linarith [D.hpd] | grind
      · split_ifs <;> nlinarith [D.hinv,D.hpd,D.hd,D.hp,D.hb0]
    simp [ao]
  refine ⟨by simp [H,cnt],?_,fun S T a h ha => (cur S T a h ha).1,
    fun S T a h ha => (cur S T a h ha).2,
    fun S T h => (D.row_ratio S T h).2.1,fun S T h => by simpa using (D.row_ratio S T h).2.2⟩
  intro S T h
  have u := D.row_ratio S (T \ S) (disjoint_left.mpr (fun _ b v => (mem_sdiff.mp v).2 b))
  rw [union_sdiff_self_eq_union,union_eq_right.mpr h] at u
  linarith [u.1,u.2.2]

def make (O : Finset V) (size : O.card = q*l) (hq : 0 < q) (hl : 0 < l) (k2 : 2 ≤ q*l)
    (gp : 0 < g) (gu : g ≤ 1) (bp : 0 ≤ β)
    (fl : (q*l:ℕ)*(1-β) ≤ g*((q*l:ℕ)-β)) : Base V q l g β := by
  let k : ℝ := ↑(q*l:ℕ)
  have hk : 2 ≤ k := by unfold k; exact_mod_cast k2
  have kp : 0 < k := by linarith
  have d : 0 < k-1 := by linarith
  let p := g/k
  have eq : p*k = g := div_mul_cancel₀ _ kp.ne'
  refine ⟨O,p,(1-p)/(k-1),div_pos gp kp,(le_div_iff₀ d).mpr (by linarith),?_,eq,?_,size,hq,hl,gp,gu,bp⟩
  · rw [← mul_div_assoc,div_le_iff₀ d]
    apply le_of_mul_le_mul_right _ kp
    change k*(1-β) ≤ g*(k-β) at fl
    rw [← eq] at fl
    linarith
  · change (1-p)/(k-1)*k+(p-(1-p)/(k-1))=1
    field_simp; ring
end Base
end WeaklyModularCurvature.Triples
