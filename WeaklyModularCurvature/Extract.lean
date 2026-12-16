import WeaklyModularCurvature.Converse

noncomputable section
namespace WeaklyModularCurvature.Interaction
open Finset Completion Prefix
set_option maxHeartbeats 1800000

variable {V : Type} [DecidableEq V] {m : ℕ} {O : Finset V}
    {Q : ℕ → Finset V} {F : Finset V → ℝ}

def bins (O : Finset V) (Q : ℕ → Finset V) (i : ℕ) := if i=0 then O else Q (i-1)

lemma apart (path : Path F Q 1 (m+1)) (dis : Disjoint (runA Q m) O)
    (i) (hi : i ≤ m) (j) (hj : j ≤ m) (ne : i ≠ j) :
    Disjoint (bins O Q i) (bins O Q j) := by
  have other (k) (hk : k < m) : Disjoint (Q k) O := dis.mono_left (past_mem Q k m hk)
  cases i <;> cases j <;> simp only [bins,ite_true,Nat.succ_ne_zero,ite_false,Nat.add_sub_cancel]
  · contradiction
  · exact (other _ hj).symm
  · exact other _ hi
  rename_i i j
  by_cases l : i < j
  · exact ((path.dis j (by omega)).mono_right (past_mem Q i j l)).symm
  exact (path.dis i (by omega)).mono_right (past_mem Q j i (by omega))

lemma mk_fibers (path : Path F Q 1 (m+1)) (dis : Disjoint (runA Q m) O)
    (size : O.card = m+1) (ok : grid m = true) (lay : layout m = true) :
    ∃ D, Fibers m (bins O Q) D := by
  classical
  have len (i) (hi : i ≤ m) : (bins O Q i).card = capacity m i := by
    cases i with
    | zero => simpa [bins,capacity] using size
    | succ i => simpa [bins,capacity] using path.size i (by omega)
  choose! D mono sub card using fun i hi => chain _ _ (len i hi).ge
  exact ⟨D,lay,ok,len,apart path dis,mono,sub,card⟩

variable {D : ℕ → ℕ → Finset V}

lemma empty_point (p : Fibers m (bins O Q) D) : point m D 0 = ∅ := by
  apply eq_empty_of_forall_notMem
  intro a ha
  obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
  have u := Nat.le_of_lt_succ (mem_range.mp hi)
  have t := beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.gridOK).1 i
    (List.mem_range.mpr (Nat.lt_succ_of_le u)))
  rw [t,card_eq_zero.mp (p.len i u 0 (by omega))] at h
  contradiction

lemma goal_point (p : Fibers m (bins O Q) D) : point m D ((m+1)*2^m) = O := by
  have e (i) (hi : i ≤ m) : digit m ((m+1)*2^m) i = if i=0 then m+1 else 0 :=
    beq_iff_eq.mp (List.all_eq_true.mp (Bool.and_eq_true_iff.mp p.layoutOK).2 i
      (List.mem_range.mpr (Nat.lt_succ_of_le hi)))
  have full : D 0 (m+1) = O := by
    apply eq_of_subset_of_card_le (p.sub 0 (by omega) _)
    rw [p.len 0 (by omega) _ (by simp [capacity])]
    simpa [bins,capacity] using (p.size 0 (by omega)).le
  have zero : digit m ((m+1)*2^m) 0 = m+1 := e 0 (by omega)
  apply Subset.antisymm
  · intro a ha
    obtain ⟨i,hi,h⟩ := mem_biUnion.mp ha
    have l := Nat.le_of_lt_succ (mem_range.mp hi)
    by_cases t : i=0
    · subst i; rwa [zero,full] at h
    rw [e i l,ite_eq_right t,card_eq_zero.mp (p.len i l 0 (by omega))] at h
    contradiction
  exact fun a ha => mem_biUnion.mpr ⟨0,mem_range.mpr (by omega),by rw [zero,full]; exact ha⟩

lemma prefix_point (p : Fibers m (bins O Q) D)
    (i) (hi : i ≤ m) : before m i < width m ∧ point m D (before m i) = runA Q i := by
  have small (t) : before m t < width m := by
    have h : 0 < (2:ℕ)^m := by positivity
    unfold before width
    exact lt_of_le_of_lt (Nat.sub_le _ _) (lt_mul_of_one_lt_left h (by omega))
  refine ⟨small i,?_⟩
  induction i with
  | zero => simpa [before,runA] using empty_point p
  | succ i ih =>
    have l : i < m := by omega
    have dig : digit m (before m i) (i+1) = 0 := by
      have h := (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp p.layoutOK).1).2
      have u := List.all_eq_true.mp (List.all_eq_true.mp h i (List.mem_range.mpr (Nat.lt_succ_of_le l.le)))
        (i+1) (List.mem_range.mpr (Nat.lt_succ_of_le hi))
      simpa using u
    obtain ⟨a,ha,_,e⟩ := p.next (small i) hi (by simp [room,dig])
    have card : (Q i).card = 1 := by simpa [bins,capacity] using p.size (i+1) hi
    have eq : Q i = {a} := eq_of_subset_of_card_le
      (show {a} ⊆ Q i by simpa [bins] using ha) (by simp [card]) |>.symm
    have add : before m (i+1) = before m i+step m (i+1) := by
      have le : (2:ℕ)^(m-i) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
      have h : (2:ℕ)^(m-i) = 2^(m-(i+1))*2 := by
        rw [← pow_succ,show m-(i+1)+1=m-i by omega]
      unfold before step; omega
    rw [add,e,ih l.le,runA_succ,eq,union_singleton]

end WeaklyModularCurvature.Interaction
