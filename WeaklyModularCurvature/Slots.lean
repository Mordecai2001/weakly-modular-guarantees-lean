import WeaklyModularCurvature.Transfer
import WeaklyModularCurvature.Comparator
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset Completion Prefix JT
set_option maxHeartbeats 1400000
abbrev World (q N : ℕ) := Fin (q*(N+1)) ⊕ (Fin N × Fin q) ⊕ Fin (2*(q*(N+1)))
variable {q N n d : ℕ}
def O (q N : ℕ) : Finset (World q N) := univ.image Sum.inl
def label (i : Fin N) (a : Fin q) : World q N := .inr (.inl (i,a))
def Q (q N i : ℕ) : Finset (World q N) :=
  if hi : i < N then univ.image (label ⟨i,hi⟩) else ∅
def idx (hq : 0 < q) : World q N → Fin q
  | .inr (.inl (_,a)) => a
  | _ => ⟨0,hq⟩
def pos (S : Finset (Fin N)) (i : ℕ) := (S.filter fun j => j.val < i).card
def key (n : ℕ) (S : Finset (Fin N)) (T : Finset (Fin q)) : World q N → ℕ
  | .inr (.inl (i,a)) => if i ∈ S ∧ a ∈ T then pos S i.val else n
  | _ => n

lemma lab_inj (i : Fin N) : Function.Injective (@label q N i) := by
  intro a b; simp [label]
lemma O_card : (O q N).card = q*(N+1) := by simp [O,card_image_of_injective _ Sum.inl_injective]
lemma Q_card (i) (hi : i < N) : (Q q N i).card = q := by
  simp [Q,hi,card_image_of_injective _ (lab_inj _)]
lemma Q_mem {i} (hi : i < N) (x : World q N) :
    x ∈ Q q N i ↔ ∃ a, x = label ⟨i,hi⟩ a := by simp [Q,hi,eq_comm]
lemma trace (i) (x : World q N) : x ∈ runA (Q q N) i ↔
    ∃ j : Fin N, ∃ a, j.val < i ∧ x = label j a := by
  induction i with
  | zero => simp [runA]
  | succ i ih =>
    rw [runA_succ,mem_union,ih]
    constructor
    · rintro (⟨j,a,h,e⟩|h)
      · exact ⟨j,a,by omega,e⟩
      by_cases l : i < N
      · obtain ⟨a,e⟩ := (Q_mem l x).mp h
        exact ⟨⟨i,l⟩,a,by simp,e⟩
      simp [Q,l] at h
    rintro ⟨j,a,h,rfl⟩
    by_cases l : j.val < i
    · exact .inl ⟨j,a,l,rfl⟩
    have e : i = j.val := by omega
    subst i
    exact .inr ((Q_mem j.isLt _).mpr ⟨a,rfl⟩)
lemma noO (i) : Disjoint (runA (Q q N) i) (O q N) := by
  apply disjoint_left.mpr
  intro x hx
  obtain ⟨j,a,_,rfl⟩ := (trace i x).mp hx
  simp [O,label]
lemma future (i : ℕ) (j : Fin N) (ij : i ≤ j.val) (a : Fin q) :
    label j a ∉ runA (Q q N) i := by
  rw [trace]; simp [label]; grind
lemma prior_dis (i) (hi : i < N) : Disjoint (Q q N i) (runA (Q q N) i) := by
  apply disjoint_left.mpr
  intro a ha
  obtain ⟨t,rfl⟩ := (Q_mem hi a).mp ha
  exact future _ _ le_rfl _
lemma pos_mono (S : Finset (Fin N)) : Monotone (pos S) :=
  fun _ _ h => card_le_card (fun _ ha => mem_filter.mpr ⟨(mem_filter.mp ha).1,lt_of_lt_of_le (mem_filter.mp ha).2 h⟩)

lemma pos_succ (S : Finset (Fin N)) (i : Fin N) :
    pos S (i.val+1) = pos S i.val + if i ∈ S then 1 else 0 := by
  by_cases h : i ∈ S
  · have e : S.filter (fun j => j.val < i.val+1) =
        insert i (S.filter fun j => j.val < i.val) := by
      ext j; simp [Fin.ext_iff]; grind
    unfold pos; rw [e]; simp [h]
  have e : S.filter (fun j => j.val < i.val+1) = S.filter fun j => j.val < i.val := by
    ext j; simp; grind
  unfold pos; rw [e]; simp [h]

lemma pos_small (S : Finset (Fin N)) (cap : S.card ≤ n) (i) : pos S i ≤ n :=
  (card_le_card (filter_subset _ S)).trans cap

lemma pos_lt {S : Finset (Fin N)} (cap : S.card ≤ n) {i : Fin N} (hi : i ∈ S) :
    pos S i.val < n := by
  have h := pos_small S cap (i.val+1)
  rwa [pos_succ,ite_eq_left hi] at h

lemma room_key (S : Finset (Fin N)) (T : Finset (Fin q)) (size : T.card = d) :
    room d n (key n S T) := by
  intro A i hi
  have unique (u v : Fin N) (hu : u ∈ S) (hv : v ∈ S)
      (e : pos S u.val = pos S v.val) : u = v := by
    rcases lt_trichotomy u.val v.val with l|l|l
    · have p := pos_mono S l
      rw [pos_succ,ite_eq_left hu] at p
      omega
    · exact Fin.ext l
    have p := pos_mono S l
    rw [pos_succ,ite_eq_left hv] at p
    omega
  by_cases a : ∃ j ∈ S, pos S j.val = i
  · obtain ⟨j,hj,e⟩ := a
    rw [← size,← card_image_of_injective T (lab_inj j)]
    apply card_le_card
    intro x hx
    have t := (mem_filter.mp hx).2
    rcases x with x|(⟨k,b⟩|x)
    · simp [key] at t; omega
    · change (if k ∈ S ∧ b ∈ T then pos S k.val else n) = i at t
      split at t
      next h => rw [unique k j h.1 hj (t.trans e.symm)]; exact mem_image.mpr ⟨b,h.2,rfl⟩
      omega
    simp [key] at t; omega
  have emp : A.filter (fun x => key n S T x = i) = ∅ := by
    apply eq_empty_of_forall_notMem
    intro x hx
    have t := (mem_filter.mp hx).2
    rcases x with x|(⟨k,b⟩|x)
    · simp [key] at t; omega
    · change (if k ∈ S ∧ b ∈ T then pos S k.val else n) = i at t
      split at t
      next h => exact a ⟨k,h.1,t⟩
      omega
    simp [key] at t; omega
  simp [count,emp]

lemma run_number (ok : digitsOK d n = true) (S : Finset (Fin N)) (T : Finset (Fin q))
    (size : T.card = d) (cap : S.card ≤ n) (i) (hi : i ≤ N) :
    number d n (key n S T) (runA (Q q N) i) = stop d n (pos S i) := by
  induction i with
  | zero => simp [number,runA,pos,stop]
  | succ i ih =>
    let j : Fin N := ⟨i,hi⟩
    have l : i < N := hi
    rw [runA_succ,number,sum_union (prior_dis i l).symm,← number,ih l.le,
      Q,dite_eq_left l,sum_image (lab_inj j).injOn]
    change stop d n (pos S j.val) + (∑ a : Fin q,
      if (if j ∈ S ∧ a ∈ T then pos S j.val else n) < n then
        stride d n (if j ∈ S ∧ a ∈ T then pos S j.val else n) else 0) = stop d n (pos S (j.val+1))
    rw [pos_succ]
    by_cases u : j ∈ S
    · have k := pos_lt cap u
      have e (a : Fin q) : (if (if j ∈ S ∧ a ∈ T then pos S j.val else n) < n then
          stride d n (if j ∈ S ∧ a ∈ T then pos S j.val else n) else 0) =
            if a ∈ T then stride d n (pos S j.val) else 0 := by
        by_cases h : a ∈ T <;> simp [u,h,k]
      simp only [e,ite_eq_left u]
      rw [← sum_filter,filter_mem_eq_inter,univ_inter,sum_const,smul_eq_mul,size]
      exact beq_iff_eq.mp (List.all_eq_true.mp
        (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp ok).1).2 _ (List.mem_range.mpr k))
    simp [u]
end WeaklyModularCurvature.Triples
