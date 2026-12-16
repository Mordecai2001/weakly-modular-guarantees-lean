import WeaklyModularCurvature.Value
import WeaklyModularCurvature.Capacity
namespace WeaklyModularCurvature.Triples
open Finset Completion
noncomputable section
set_option maxHeartbeats 1500000

/-- Slots are numbered from zero in chronological order. -/
def radix (d n : ℕ) := (d+1)^n
def stride (d n i : ℕ) := radix d (n-1-i)
def coord (d n x i : ℕ) := x / stride d n i % (d+1)
def stop (d n t : ℕ) := radix d n - radix d (n-t)
def leq (d n x y : ℕ) := ∀ i < n, coord d n x i ≤ coord d n y i
def mass (d n x y : ℕ) (f : ℕ → ℝ) :=
  ∑ i ∈ range n, ((coord d n y i : ℝ)-coord d n x i)*(f (x+stride d n i)-f x)
def marginal (d n x i : ℕ) (f : ℕ → ℝ) := f (x+stride d n i)-f x
def cmp (c k a b : ℝ) := 0 ≤ a ∧ c*a ≤ b ∧ k*b ≤ a
def ratios (h a u : ℝ) := 4*a ≤ 5*u ∧ h*u ≤ a
structure ValidRow (d n x y : ℕ) (c h k U : ℝ) (B D : ℕ → ℝ) : Prop where
  order : B x-D x ≤ B y-D y
  cap : B x-D x ≤ (1-c)*U
  b : ratios h (B y-B x) (mass d n x y B)
  e : ratios h (D y-D x) (mass d n x y D)
  mix : h*(mass d n x y B+U-(B x-D x)) ≤ B y-B x+U-(B y-D y)
  compare : ∀ i < n, coord d n y i < d →
    cmp c k (marginal d n x i B) (marginal d n y i B) ∧
    cmp c k (marginal d n x i D) (marginal d n y i D) ∧
    cmp c k (marginal d n x i B) (marginal d n y i D)

structure Tile (d n : ℕ) (c h k r U : ℝ) (B D : ℕ → ℝ) : Prop where
  pos : 0 < U
  path : ∀ t ≤ n, B (stop d n t) = t*d*r ∧ D (stop d n t) = t*d*c ∧
    ∀ i < n, t ≤ i → marginal d n (stop d n t) i B ≤ 1 ∧
      (t = i → marginal d n (stop d n t) i B = 1)
  rows : ∀ x < radix d n, ∀ y < radix d n, leq d n x y → ValidRow d n x y c h k U B D

def digitsOK (d n : ℕ) : Bool :=
  ((List.range (n+1)).all fun t =>
    (List.range n).all fun i => coord d n (stop d n t) i == (if i < t then d else 0)) &&
  ((List.range n).all fun t => stop d n t + d*stride d n t == stop d n (t+1)) &&
  (List.range (radix d n)).all fun x =>
    (List.range n).all fun i => !(decide (coord d n x i < d)) ||
      (decide (x+stride d n i < radix d n) && (List.range n).all fun j =>
      coord d n (x+stride d n i) j == coord d n x j + if i=j then 1 else 0)

lemma digits {d n : ℕ} (hd : d=1 ∨ d=2) (hn : n=1 ∨ n=2 ∨ n=3) :
    digitsOK d n = true := by
  rcases hd with rfl|rfl <;> rcases hn with rfl|rfl|rfl <;> decide +kernel

variable {V : Type} [DecidableEq V] {d n : ℕ}
def number (d n : ℕ) (j : V → ℕ) (S : Finset V) :=
  ∑ a ∈ S, if j a < n then stride d n (j a) else 0
def count (j : V → ℕ) (S : Finset V) (i : ℕ) := (S.filter fun a => j a = i).card
def room (d n : ℕ) (j : V → ℕ) := ∀ S i, i < n → count j S i ≤ d

variable {j : V → ℕ} (ok : digitsOK d n = true) (sz : room d n j)
include ok sz

theorem decode (S : Finset V) : number d n j S < radix d n ∧
    ∀ i < n, coord d n (number d n j S) i = count j S i := by
  induction S using Finset.induction_on with
  | empty =>
    have init := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).1
    refine ⟨by simp [number,radix],?_⟩
    intro i hi
    have e := List.all_eq_true.mp (List.all_eq_true.mp init 0 (List.mem_range.mpr (by omega)))
      i (List.mem_range.mpr hi)
    simpa [count,number,stop] using e
  | @insert a S ha ih =>
    have cnt (i) : count j (insert a S) i = count j S i + if j a = i then 1 else 0 := by
      by_cases e : j a = i <;> simp [count,filter_insert,e,ha]
    have add : number d n j (insert a S) = number d n j S +
        if j a < n then stride d n (j a) else 0 := by simp [number,sum_insert ha,add_comm]
    rw [add]
    by_cases ia : j a < n
    · have l := sz (insert a S) _ ia
      rw [cnt,ite_eq_left rfl] at l
      have free : coord d n (number d n j S) (j a) < d := by rw [ih.2 _ ia]; exact l
      have e := List.all_eq_true.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp ok).2 _
        (List.mem_range.mpr ih.1)) _ (List.mem_range.mpr ia)
      simp only [free,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at e
      rw [ite_eq_left ia]
      refine ⟨e.1,?_⟩
      intro i hi
      rw [cnt,← ih.2 i hi]
      exact beq_iff_eq.mp (List.all_eq_true.mp e.2 _ (List.mem_range.mpr hi))
    rw [ite_eq_right ia,add_zero]
    refine ⟨ih.1,?_⟩
    intro i hi
    rw [cnt,ite_eq_right (show j a ≠ i by omega),add_zero,ih.2 i hi]

lemma nested {A B : Finset V} (u : A ⊆ B) : leq d n (number d n j A) (number d n j B) := by
  intro i hi
  rw [(decode ok sz _).2 _ hi,(decode ok sz _).2 _ hi]
  exact card_le_card (filter_subset_filter _ u)

lemma space (S : Finset V) (a : V) (ha : a ∉ S) (hi : j a < n) :
    coord d n (number d n j S) (j a) < d := by
  rw [(decode ok sz _).2 _ hi]
  have u := sz (insert a S) _ hi
  simpa [count,filter_insert,ha,Nat.succ_le_iff] using u

omit ok sz in
lemma gain_number (d n : ℕ) (j : V → ℕ) (F : ℕ → ℝ) (U : ℝ) (S a) (ha : a ∉ S) :
    gain (fun A => F (number d n j A)/U) S a =
      if j a < n then marginal d n (number d n j S) (j a) F/U else 0 := by
  by_cases h : j a < n <;> simp [gain,number,marginal,sub_div,h,sum_insert ha,add_comm]

lemma sum_number (F : ℕ → ℝ) (U : ℝ) (A T : Finset V) (dis : Disjoint A T) :
    (∑ a ∈ T, gain (fun S => F (number d n j S)/U) A a) =
      mass d n (number d n j A) (number d n j (A∪T)) F / U := by
  let v := fun i => marginal d n (number d n j A) i F
  have s (i) (hi : i ∈ range n) :
      ((coord d n (number d n j (A∪T)) i:ℝ)-coord d n (number d n j A) i)*v i =
        ∑ a ∈ T, if j a = i then v i else 0 := by
    have l := mem_range.mp hi
    have e : count j (A∪T) i = count j A i + count j T i := by
      unfold count; rw [filter_union,card_union_of_disjoint (dis.mono (filter_subset _ _) (filter_subset _ _))]
    rw [(decode ok sz _).2 i l,(decode ok sz _).2 i l,e,← sum_filter,sum_const,nsmul_eq_mul]
    push_cast; unfold count; ring
  dsimp only [v,marginal] at s
  unfold mass
  rw [sum_congr rfl s,sum_comm,sum_div]
  apply sum_congr rfl
  intro a ha
  rw [gain_number d n j F U A a (disjoint_right.mp dis ha)]
  by_cases h : j a < n <;> simp [v,h,marginal]

end
end WeaklyModularCurvature.Triples
