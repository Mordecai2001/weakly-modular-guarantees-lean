import WeaklyModularCurvature.Fibers

namespace WeaklyModularCurvature.Interaction
open Finset Completion
noncomputable section
set_option maxHeartbeats 1800000

variable {V : Type} [DecidableEq V] {m : ℕ}
    {B : ℕ → Finset V} {D : ℕ → ℕ → Finset V} {H : Finset V → ℝ}

def flat (m : ℕ) (B : ℕ → Finset V) (H : Finset V → ℝ) :=
  ∀ i ≤ m, ∀ S a b, a ∈ B i → b ∈ B i → a ∉ S → b ∉ S → gain H S a = gain H S b

namespace Fibers
variable (p : Fibers m B D) (symm : flat m B H)
    {x y i : ℕ}
include p symm

lemma unit_gain (hx : x < width m) (hi : i ≤ m)
    (a) (ha : a ∈ B i) (out : a ∉ point m D x) :
    gain H (point m D x) a = H (point m D (x+step m i)) - H (point m D x) := by
  have room' : digit m x i < capacity m i := by
    have sub : D i (digit m x i) ⊂ B i :=
      ⟨p.sub i hi _,fun t => out ((p.onAxis x hi a ha).mpr (t ha))⟩
    simpa only [p.len i hi _ (p.cap hx hi),p.size i hi] using card_lt_card sub
  obtain ⟨b,bh,n,eq⟩ := p.next hx hi (decide_eq_true room')
  rw [eq,symm i hi _ a b ha bh out n]; rfl

lemma mass (hx : x < width m) (hy : y < width m) (le : nested m x y = true) :
    ∑ a ∈ point m D y \ point m D x, gain H (point m D x) a =
      start m (fun t => H (point m D t)) x y := by
  let U := fun i => D i (digit m y i) \ D i (digit m x i)
  have eq : point m D y \ point m D x = (range (m+1)).biUnion U := by
    ext a
    constructor
    · intro u
      obtain ⟨v,w⟩ := mem_sdiff.mp u
      obtain ⟨i,hi,t⟩ := mem_biUnion.mp v
      exact mem_biUnion.mpr ⟨i,hi,mem_sdiff.mpr ⟨t,fun r => w (mem_biUnion.mpr ⟨i,hi,r⟩)⟩⟩
    intro u
    obtain ⟨i,hi,t⟩ := mem_biUnion.mp u
    obtain ⟨v,w⟩ := mem_sdiff.mp t
    have k := Nat.le_of_lt_succ (mem_range.mp hi)
    exact mem_sdiff.mpr ⟨mem_biUnion.mpr ⟨i,hi,v⟩,
      fun r => w ((p.onAxis x k a (p.sub i k _ v)).mp r)⟩
  have dis : Set.PairwiseDisjoint ↑(range (m+1)) U := by
    intro i hi j hj ne
    have a := Nat.le_of_lt_succ (mem_range.mp hi)
    have b := Nat.le_of_lt_succ (mem_range.mp hj)
    exact (p.sep i a j b ne).mono (Subset.trans sdiff_subset (p.sub i a _))
      (Subset.trans sdiff_subset (p.sub j b _))
  rw [eq,sum_biUnion dis]
  apply sum_congr rfl
  intro i hi
  have l := Nat.le_of_lt_succ (mem_range.mp hi)
  have lt : digit m x i ≤ digit m y i :=
    of_decide_eq_true (List.all_eq_true.mp le i (List.mem_range.mpr (Nat.lt_succ_of_le l)))
  have card : ((U i).card:ℝ) = (diffCount m x y i:ℝ) := by
    unfold U diffCount
    rw [card_sdiff_of_subset (p.mono i l lt),p.len i l _ (p.cap hy l),p.len i l _ (p.cap hx l)]
    rw [Nat.cast_sub lt]; push_cast; rfl
  rw [← card,← nsmul_eq_mul,← sum_const]
  apply sum_congr rfl
  intro a ha
  obtain ⟨u,v⟩ := mem_sdiff.mp ha
  exact p.unit_gain symm hx l a (p.sub i l _ u)
    (fun t => v ((p.onAxis x l a (p.sub i l _ u)).mp t))

theorem pair_sound (hv : Valid H (4/5) (17/20) (1/20) (1/2))
    (hx : x < width m) (hy : y < width m) (zero : H (point m D 0) = 0) :
    ∀ r ∈ pairRows m x y, 0 ≤ evalRow (fun t => H (point m D t)) r := by
  let f := fun t => H (point m D t)
  intro r hr
  by_cases eq : x = y
  · subst y
    simp only [pairRows,beq_self_eq_true,ite_true] at hr
    obtain ⟨i,h,rfl⟩ := List.mem_map.mp hr
    obtain ⟨l,t⟩ := List.mem_filter.mp h
    have il := Nat.le_of_lt_succ (List.mem_range.mp l)
    obtain ⟨a,ha,n,e⟩ := p.next hx il t
    rw [eval_compact _ zero]
    norm_num [evalRow,e]
    linarith [hv.mono (point m D x) _ (subset_insert a _)]
  by_cases le : nested m x y = true
  case neg => simp [pairRows,eq,le] at hr
  have sub := p.inc le
  simp only [pairRows,beq_eq_false_iff_ne.mpr eq,Bool.false_eq_true,ite_false,le,ite_true,
    List.cons_append,List.nil_append,List.mem_cons] at hr
  have d : Disjoint (point m D x) (point m D y \ point m D x) :=
    disjoint_left.mpr (fun _ a t => (mem_sdiff.mp t).2 a)
  have lo := hv.gamma _ _ d
  have hi := hv.eta _ _ d
  rw [union_sdiff_self_eq_union,union_eq_right.mpr sub,p.mass symm hx hy le] at lo hi
  have s : start m f x y =
      ((axes m).map fun i => (diffCount m x y i:ℝ)*f (x+step m i)).sum -
        (((axes m).map (diffCount m x y)).sum:ℝ)*f x := by
    unfold start
    simp only [mul_sub,sum_sub_distrib,← sum_mul]
    unfold axes
    rw [← List.sum_toFinset _ (show (List.range (m+1)).Nodup from List.nodup_range),← List.sum_toFinset _ (show (List.range (m+1)).Nodup from List.nodup_range)]
    have e : (List.range (m+1)).toFinset = range (m+1) := by ext; simp
    simp [e]
  change 4/5*(f y-f x) ≤ start m f x y at lo
  change 17/20*start m f x y ≤ f y-f x at hi
  change 0 ≤ evalRow f r
  rw [s] at lo hi
  rcases hr with rfl|rfl|w
  · rw [eval_compact f zero]
    simp only [List.cons_append,List.nil_append,evalRow,eval_steps]
    push_cast at lo ⊢; linarith only [lo]
  · rw [eval_compact f zero]
    simp only [List.cons_append,List.nil_append,evalRow,eval_steps]
    push_cast at hi ⊢; linarith only [hi]
  obtain ⟨i,h,w⟩ := List.mem_flatMap.mp w
  obtain ⟨l,t⟩ := List.mem_filter.mp h
  have il := Nat.le_of_lt_succ (List.mem_range.mp l)
  obtain ⟨a,ha,n⟩ := p.free hy il t
  have u := hv.lo _ _ a sub n
  have v := hv.hi _ _ a sub n
  rw [p.unit_gain symm hy il a ha n,p.unit_gain symm hx il a ha (fun z => n (sub z))] at u v
  simp only [List.mem_cons,List.not_mem_nil,or_false] at w
  rcases w with rfl|rfl <;> rw [eval_compact f zero] <;> norm_num [evalRow,f] <;> linarith only [u,v]

end Fibers
end
end WeaklyModularCurvature.Interaction
