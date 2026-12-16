import WeaklyModularCurvature.Labeled
import WeaklyModularCurvature.Bounds
import WeaklyModularCurvature.Necessary
noncomputable section
namespace WeaklyModularCurvature.Interaction
open Finset Prefix Completion
set_option maxHeartbeats 1000000

abbrev Label (m : ℕ) := Fin (m+1) ⊕ Fin (2*(m+1))
def color {m} : Label m → ℕ := Sum.elim (fun _ => 0) (fun i => i.val+1)
def goal (m : ℕ) : Finset (Label m) := univ.image Sum.inl
def item (m i : ℕ) : Label m :=
  .inr ⟨if i < m then i else 0, by split <;> omega⟩
def singletons (m i : ℕ) : Finset (Label m) := {item m i}

variable {m : ℕ}
lemma goal_card : (goal m).card = m+1 := by
  simp [goal,card_image_of_injective _ Sum.inl_injective]

lemma coloring : fits m (@color m) := by
  intro A i _
  split
  next e =>
    subst i
    rw [← goal_card (m := m)] -- replace only the capacity
    apply card_le_card
    intro a ha
    have h := (mem_filter.mp ha).2
    cases a <;> simp [goal,color] at *
  next ne =>
    apply card_le_one.mpr
    intro a ha b hb
    have h := (mem_filter.mp ha).2
    have k := (mem_filter.mp hb).2
    cases a <;> cases b <;> simp [color] at * <;> grind

lemma position {i} (hi : i < m) : color (item m i) = i+1 := by
  simp [item,color,hi]

lemma prior (i) (hi : i ≤ m) (a : Label m) :
    a ∈ runA (singletons m) i ↔ 0 < color a ∧ color a ≤ i := by
  induction i with
  | zero => simp [runA]; omega
  | succ i ih =>
    have l : i < m := by omega
    have e : a = item m i ↔ color a = i+1 := by
      cases a <;> simp [item,color,l,Fin.ext_iff]
    rw [runA_succ,mem_union,ih (by omega),singletons,mem_singleton,e]
    omega

lemma at_round (i) (hi : i ≤ m) :
    code m color (runA (singletons m) i) = 2^m - 2^(m-i) := by
  induction i with
  | zero => simp [code,runA]
  | succ i ih =>
    have l : i < m := by omega
    have out : item m i ∉ runA (singletons m) i := by simp [prior i l.le,position l]
    rw [runA_succ,singletons,union_singleton,code,sum_insert out,position l,
      ite_eq_left hi,← code,ih l.le,step]
    have le : (2:ℕ)^(m-i) ≤ 2^m := Nat.pow_le_pow_right (by decide) (by omega)
    have eq : (2:ℕ)^(m-i) = 2^(m-(i+1))*2 := by
      rw [← pow_succ, show m-(i+1)+1=m-i by omega]
    omega

lemma goal_index : code m color (goal m) = (m+1)*2^m := by
  rw [code,goal,sum_image (by exact Sum.inl_injective.injOn)]
  simp [color,step]

lemma prefix_path {f} (ok : grid m = true) (hf : feasible m f) :
    Path (fun S => f (code m color S)) (singletons m) 1 m := by
  refine ⟨fun i _ => card_singleton _,?_,?_⟩
  · intro i hi
    simp [singletons,disjoint_singleton_left,prior i hi.le,position hi]
  intro i hi a ha z hz zo
  obtain rfl := mem_singleton.mp ha
  have h : item m i ∉ runA (singletons m) i := by simp [prior i hi.le,position hi]
  rw [coded_gain _ _ _ _ _ h,coded_gain _ _ _ _ _ hz,position hi,ite_eq_left (show i+1 ≤ m from hi)]
  by_cases valid : color z ≤ m
  · rw [ite_eq_left valid,at_round _ hi.le]
    have dif : color z ≠ i+1 := by
      intro d; apply zo; rw [singletons,mem_singleton]
      cases z <;> simp [item,color,hi,Fin.ext_iff] at * <;> omega
    have cmp : color z = 0 ∨ i+1 < color z := by rw [prior i hi.le] at hz; omega
    have ax : color z ∈ (axes m).filter (fun j => j == 0 || i+1 < j) := by
      simp [axes]; omega
    have test := hf.2.2 (width m) 0
    simp only [blockRows,lt_self_iff_false,false_and,ite_false,beq_self_eq_true,ite_true] at test
    have l := test _ (List.mem_flatMap.mpr ⟨i,List.mem_range.mpr hi,List.mem_map.mpr ⟨_,ax,rfl⟩⟩)
    norm_num [evalRow] at l
    linarith
  · rw [ite_eq_right valid]
    have d := decoding (m := m) (by assumption) coloring (runA (singletons m) i)
    exact count_mono hf d.1 hi (by
      have t := available coloring _ _ h (show color (item m i) ≤ m by rw [position hi]; omega)
        (d.2 _ (by rw [position hi]; omega))
      simpa [position hi] using t)

/-- A feasible table produces an actual greedy run with at most the
claimed objective, including the terminal singleton. -/
theorem realize {f} (ok : grid m = true) (hf : feasible m f) :
    ∃ G R, Valid G (4/5) (17/20) (1/20) (1/2) ∧ G (goal m) = 1 ∧
      Path G R 1 (m+1) ∧ G (runA R (m+1)) ≤ f (2^(m+1)-1) := by
  let F := fun S : Finset (Label m) => f (code m color S)
  let Q := singletons m
  have path := prefix_path ok hf
  have size : (goal m).card = 1*(m+1) := by simp [goal_card]
  have room : 3*(1*(m+1)) ≤ Fintype.card (Label m) := by simp [Label]; omega
  obtain ⟨Z,zs,zd,zo⟩ := reserve path size room
  obtain ⟨G,R,v,o,p,le,_⟩ := complete (labeled ok coloring hf) path (by decide) size
    (by norm_num) (by norm_num) (by norm_num) (by norm_num) (by norm_num)
    (r := 1) (by norm_num) (by norm_num) Z zs zd zo
  refine ⟨G,R,v,by rw [o,goal_index,hf.2.1],p,le.trans_eq ?_⟩
  let A := runA Q m
  have zero (a) (ha : a ∈ goal m) : color a = 0 := by
    obtain ⟨t,_,rfl⟩ := mem_image.mp ha; rfl
  have out (a) (ha : a ∈ goal m) : a ∉ A := by
    simp [A,Q,prior m le_rfl,zero a ha]
  have diff : goal m \ A = goal m := sdiff_eq_self_of_disjoint (disjoint_left.mpr out)
  have gm (a) (ha : a ∈ goal m) :
      gain F A a = f (2^(m+1)-1)-F A := by
    unfold F
    rw [coded_gain _ _ _ _ _ (out a ha),zero a ha,ite_eq_left (Nat.zero_le _)]
    have e : code m color A+step m 0 = 2^(m+1)-1 := by
      unfold A Q
      rw [at_round m le_rfl,step,Nat.sub_self,pow_zero,Nat.sub_zero,pow_succ]
      have : 0 < (2:ℕ)^m := by positivity
      omega
    rw [e]
  change F A+1*(↑(1:ℕ):ℝ)*mean F A (goal m) = _
  rw [mean,diff,sum_congr rfl gm,sum_const,nsmul_eq_mul,goal_card]
  push_cast; field_simp; ring

theorem witness4_run : ∃ G R, Valid G (4/5) (17/20) (1/20) (1/2) ∧ G (goal 4) = 1 ∧
    Path G R 1 5 ∧ G (runA R 5) ≤ value4 := by rw [← attained4]; exact realize grid4 valid4
theorem witness5_run : ∃ G R, Valid G (4/5) (17/20) (1/20) (1/2) ∧ G (goal 5) = 1 ∧
    Path G R 1 6 ∧ G (runA R 6) ≤ value5 := by rw [← attained5]; exact realize grid5 valid5

end WeaklyModularCurvature.Interaction
