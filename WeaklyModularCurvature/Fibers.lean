import WeaklyModularCurvature.Witness
namespace WeaklyModularCurvature.Interaction
open Finset Prefix Completion
noncomputable section
set_option maxHeartbeats 1600000

def capacity (m i : ℕ) := if i = 0 then m+1 else 1
def before (m i : ℕ) := 2^m - 2^(m-i)
def layout (m : ℕ) : Bool :=
  ((List.range (width m)).all fun x =>
    (axes m).all fun i => decide (digit m x i ≤ capacity m i)) &&
  ((axes m).all fun i => (axes m).all fun j =>
      digit m (before m i) j == if 0 < j ∧ j ≤ i then 1 else 0) &&
  ((axes m).all fun i =>
      digit m ((m+1)*2^m) i == if i = 0 then m+1 else 0)

theorem layout4 : layout 4 = true := by decide +kernel
theorem layout5 : layout 5 = true := by decide +kernel

variable {V : Type} [DecidableEq V] {m : ℕ}
lemma chain (S : Finset V) (n : ℕ) (size : n ≤ S.card) :
    ∃ D : ℕ → Finset V, Monotone D ∧ (∀ i, D i ⊆ S) ∧ ∀ i ≤ n, (D i).card = i := by
  induction n with
  | zero => exact ⟨fun _ => ∅,fun _ _ _ => Subset.rfl,fun _ => empty_subset _,by simp⟩
  | succ n ih =>
    obtain ⟨D,mono,sub,len⟩ := ih (by omega)
    obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card
      (show (D n).card < S.card by rw [len n le_rfl]; omega)
    refine ⟨fun i => if i ≤ n then D i else insert a (D n),?_,?_,?_⟩
    · intro i j u
      dsimp only
      split_ifs with h k
      · exact mono u
      · exact Subset.trans (mono h) (subset_insert _ _)
      · omega
      exact Subset.rfl
    · intro i; dsimp only; split
      · exact sub i
      exact insert_subset ha (sub n)
    intro i hi; dsimp only; split
    next h => exact len i h
    rw [card_insert_of_notMem na,len n le_rfl]; omega

/-- Select nested representatives separately in each class. -/
structure Fibers (m : ℕ) (B : ℕ → Finset V) (D : ℕ → ℕ → Finset V) : Prop where
  layoutOK : layout m = true
  gridOK : grid m = true
  size : ∀ i ≤ m, (B i).card = capacity m i
  sep : ∀ i ≤ m, ∀ j ≤ m, i ≠ j → Disjoint (B i) (B j)
  mono : ∀ i ≤ m, Monotone (D i)
  sub : ∀ i ≤ m, ∀ j, D i j ⊆ B i
  len : ∀ i ≤ m, ∀ j ≤ capacity m i, (D i j).card = j

def point (m : ℕ) (D : ℕ → ℕ → Finset V) (x : ℕ) :=
  (range (m+1)).biUnion fun i => D i (digit m x i)

namespace Fibers
variable {B : ℕ → Finset V} {D : ℕ → ℕ → Finset V} (p : Fibers m B D)
    {x y i : ℕ}
include p
lemma cap (hx : x < width m) (hi : i ≤ m) : digit m x i ≤ capacity m i := by
  have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p.layoutOK).1).1
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp h x
    (List.mem_range.mpr hx)) i (List.mem_range.mpr (Nat.lt_succ_of_le hi)))

lemma onAxis (x) (hi : i ≤ m) (a) (ha : a ∈ B i) :
    a ∈ point m D x ↔ a ∈ D i (digit m x i) := by
  constructor
  · intro mem
    obtain ⟨j,hj,h⟩ := mem_biUnion.mp mem
    by_cases eq : i=j
    · subst j; exact h
    have l : j ≤ m := Nat.le_of_lt_succ (mem_range.mp hj)
    exact absurd (p.sub j l _ h) (disjoint_left.mp (p.sep i hi j l eq) ha)
  exact fun h => mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),h⟩

lemma free (hx : x < width m) (hi : i ≤ m) (room : room m x i = true) :
    ∃ a ∈ B i, a ∉ point m D x := by
  have l : digit m x i < capacity m i := of_decide_eq_true room
  obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card (show (D i (digit m x i)).card < (B i).card by
    rw [p.len i hi _ (p.cap hx hi),p.size i hi]; exact l)
  exact ⟨a,ha,fun h => na ((p.onAxis x hi a ha).mp h)⟩

lemma inc (le : nested m x y = true) : point m D x ⊆ point m D y := by
  intro a ha
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
  have l : i ≤ m := Nat.le_of_lt_succ (mem_range.mp hi)
  exact mem_biUnion.mpr ⟨i,hi,p.mono i l
    (of_decide_eq_true (List.all_eq_true.mp le i (List.mem_range.mpr (Nat.lt_succ_of_le l)))) h⟩

lemma next (hx : x < width m) (hi : i ≤ m) (free : room m x i = true) :
    ∃ a ∈ B i, a ∉ point m D x ∧ point m D (x+step m i) = insert a (point m D x) := by
  have grid := (Bool.and_eq_true_iff.mp p.gridOK).2
  have h := List.all_eq_true.mp (List.all_eq_true.mp grid x (List.mem_range.mpr hx)) i
    (List.mem_range.mpr (Nat.lt_succ_of_le hi))
  simp only [free,Bool.not_true,Bool.false_or,Bool.and_eq_true,decide_eq_true_eq] at h
  have upd (j) (hj : j ≤ m) : digit m (x+step m i) j = digit m x j+if i=j then 1 else 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp h.2 j (List.mem_range.mpr (Nat.lt_succ_of_le hj)))
  let L := D i (digit m x i)
  let U := D i (digit m (x+step m i) i)
  have len : U.card = L.card + 1 := by
    unfold U L; rw [p.len i hi _ (p.cap h.1 hi),p.len i hi _ (p.cap hx hi),upd i hi,ite_eq_left rfl]
  have sub : L ⊆ U := p.mono i hi (by simp [upd i hi])
  obtain ⟨a,ha,na⟩ := exists_mem_notMem_of_card_lt_card (show L.card < U.card by omega)
  have eq : U = insert a L := (eq_of_subset_of_card_le (insert_subset ha sub)
    (by rw [card_insert_of_notMem na,len])).symm
  have ai := p.sub i hi _ ha
  refine ⟨a,ai,fun u => na ((p.onAxis _ hi a ai).mp u),?_⟩
  apply Subset.antisymm
  · intro z hz
    obtain ⟨j,hj,v⟩ := mem_biUnion.mp hz
    by_cases e : i=j
    · subst j
      change z ∈ U at v
      rw [eq] at v
      exact insert_subset_insert a (show L ⊆ point m D x from fun _ t => mem_biUnion.mpr ⟨i,hj,t⟩) v
    rw [upd j (Nat.le_of_lt_succ (mem_range.mp hj)),ite_eq_right e,add_zero] at v
    exact mem_insert_of_mem (mem_biUnion.mpr ⟨j,hj,v⟩)
  apply insert_subset (mem_biUnion.mpr ⟨i,mem_range.mpr (Nat.lt_succ_of_le hi),ha⟩)
  apply p.inc
  apply List.all_eq_true.mpr
  intro j hj
  rw [upd j (Nat.le_of_lt_succ (List.mem_range.mp hj))]
  exact decide_eq_true (Nat.le_add_right _ _)

end Fibers
end
end WeaklyModularCurvature.Interaction
