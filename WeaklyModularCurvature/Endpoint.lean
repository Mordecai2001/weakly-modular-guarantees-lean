import WeaklyModularCurvature.Cut
import WeaklyModularCurvature.Local
noncomputable section
open Finset
namespace WeaklyModularCurvature.Triples
open Completion Prefix
set_option maxHeartbeats 800000

lemma force (h q u R t Y : ℝ) (hp : 0 < h) (hh : h ≤ 1)
    (hq : 0 < q) (hu : 0 ≤ u) (hu' : u ≤ q)
    (a : h*t ≤ R) (b : 4/5*h ≤ R+h*t)
    (d : 4/5*h*(q*(1-R)+2/5*(q-u)*t) ≤ (2*q-u)*(Y-R))
    (e : Y ≤ (2/5*h)*(2-2/5*(h-2/5))) :
    u = 0 ∧ R = 2/5*h := by
  have c : 0 < 2*q-u-4/5*h*q-8/25*(q-u) := by
    linarith [mul_le_mul_of_nonneg_right hh hq.le]
  have diff : 0 ≤ R-2/5*h := by linarith
  have p := mul_nonneg c.le diff
  have k : 0 < (2/5*h)*(1-2/5*(h-2/5)-8/25) :=
    mul_pos (by positivity) (by linarith)
  have zero : (2*q-u-4/5*h*q-8/25*(q-u))*(R-2/5*h) +
      u*((2/5*h)*(1-2/5*(h-2/5)-8/25)) ≤ 0 := by
    linarith only [d,mul_le_mul_of_nonneg_left b (show 0 ≤ 8/25*(q-u) by linarith),
      mul_le_mul_of_nonneg_left e (show 0 ≤ 2*q-u by linarith)]
  constructor
  · by_contra ne; linarith [mul_pos (lt_of_le_of_ne hu (Ne.symm ne)) k]
  · apply sub_eq_zero.mp
    by_contra ne
    linarith [mul_pos c (lt_of_le_of_ne diff (Ne.symm ne)),mul_nonneg hu k.le]

/-- A two-round run at the adverse corner cannot reach the geometric
value above the endpoint, for any batch size. -/
theorem sharp_endpoint {V : Type} [DecidableEq V] (F : Finset V → ℝ)
    (Q : ℕ → Finset V) (O : Finset V) (q : ℕ) (h β : ℝ)
    (hf : Valid F (4/5) h (2/5) β) (path : Path F Q q 2)
    (hq : 0 < q) (size : O.card = q*2) (norm : F O = 1) (hp : 0 < h) (hh : h ≤ 1)
    (eq : F (runA Q 2) ≤ (2/5*h)*(2-2/5*(h-2/5))) : h ≤ 29/35 := by
  let A := runA Q 1
  let m := mm F Q 0
  let u := sn Q O 0
  let R := F A
  let Y := F (runA Q 2)
  have qpos : (0:ℝ) < q := by exact_mod_cast hq
  have ubd : (u:ℝ) ≤ q := by
    exact_mod_cast (card_le_card (inter_subset_left (s₁ := Q 0) (s₂ := O))).trans
      (path.size 0 (by decide)).le
  have pay : RunSupermodRatio F Q 2 h := fun i hi => hf.eta _ _ (path.dis i hi).symm
  have ch := charged (O := O) path pay hq hp 0 (by decide) 2 (by norm_num)
    (by simp [runA,size]; ring_nf; exact le_rfl)
  simp only [runA,empty_union,hf.zero,sub_zero] at ch
  have mono : h*(q*m) ≤ R := by
    have h1 := (le_div_iff₀ (mul_pos hp qpos)).mp ch.1
    simpa [m,R,A,runA,mul_assoc,mul_comm,mul_left_comm] using h1
  have first : 4/5*h ≤ R+h*(q*m) := by
    have sum := hf.gamma ∅ O (by simp)
    rw [empty_union,norm,hf.zero] at sum
    have z := ch.2
    unfold mean at z
    rw [sdiff_empty,size] at z
    push_cast at z
    field_simp at z
    have a := mul_le_mul_of_nonneg_left sum hp.le
    simp only [R,A,runA,empty_union,m]
    linarith
  have cur := curvature_step_credit_run F Q O q 2 (3/5)
    (runCurvStart_of F Q _ _ _ (by norm_num; exact hf.lo))
    path.size path.dis size.le 1 (by decide)
  rw [norm] at cur
  have pout : ((q:ℝ)-u)*m ≤ PoutSum F Q O 1 := by
    have po := (round_basic_run F Q O q 2 (4/5) h hq (by norm_num) hf.zero hf.mono
      (fun i _ T d _ => hf.gamma _ T d) pay path.size path.dis path.greedy size 0 (by decide)).2.1
    simpa [PoutSum,u,m] using po
  have rem := Kn_succ Q O 0 (path.dis _ (by decide))
  have ke : ((O \ A).card:ℝ) = 2*q-u := by
    have kn : O.card = (O \ A).card+u := by simpa [Kn,runA,A,u] using rem
    rw [size] at kn
    have z := congrArg (fun n : ℕ => (n : ℝ)) kn
    push_cast at z
    linarith
  have cmp := hf.gamma A (O \ A) (disjoint_left.mpr fun _ a t => (mem_sdiff.mp t).2 a)
  rw [union_sdiff_self_eq_union] at cmp
  have last := project (N := 1) path pay hq hp size
  change R + h*q*mean F A O ≤ Y at last
  unfold mean at last
  rw [ke,← mul_div_assoc,← le_sub_iff_add_le'] at last
  have le := (div_le_iff₀ (by linarith : 0 < 2*(q:ℝ)-u)).mp last
  have d : 4/5*h*(q*(1-R)+2/5*(q-u)*(q*m)) ≤ (2*q-u)*(Y-R) := by
    have l : 4/5*(1+2/5*((q:ℝ)-u)*m-R) ≤ ∑ a ∈ O \ A, gain F A a := by
      change 1+(1-3/5)*PoutSum F Q O 1 ≤ F (A ∪ O) at cur
      unfold R; linarith
    linarith only [le,mul_le_mul_of_nonneg_left l (mul_pos hp qpos).le]
  obtain ⟨zero,e⟩ := force h q u R (q*m) Y hp hh qpos (Nat.cast_nonneg _) ubd mono first d eq
  have ao : Disjoint A O := by
    have uz : u = 0 := by exact_mod_cast zero
    simpa [A,runA,u,sn,disjoint_iff_inter_eq_empty] using uz
  have start := hf.gamma ∅ O (by simp)
  rw [empty_union,norm,hf.zero] at start
  have single (a) (ha : a ∈ O) : h * gain F ∅ a ≤ gain F A a := by
    have out := disjoint_right.mp ao ha
    have v := hf.eta ∅ (insert a A) (by simp)
    rw [empty_union,hf.zero,sum_insert out] at v
    have cost : R ≤ h*∑ z ∈ A, gain F ∅ z := by
      have l : (q:ℝ)*m ≤ ∑ z ∈ A, gain F ∅ z := by
        have y := sum_le_sum (s := Q 0) (fun x hx => mm_le F Q 0 x hx)
        simpa [sum_const,nsmul_eq_mul,path.size 0 (by decide),A,runA,m] using y
      linarith [mul_le_mul_of_nonneg_left l hp.le]
    change F A ≤ _ at cost
    change h * gain F ∅ a ≤ F (insert a A) - F A; linarith
  have stronger := sum_le_sum single
  rw [← mul_sum] at stronger
  rw [sdiff_eq_self_of_disjoint ao.symm,zero] at le
  have low : 4/5*h ≤ ∑ z ∈ O, gain F A z := by
    linarith [mul_le_mul_of_nonneg_left start hp.le]
  apply (endpoint h).mp
  apply le_of_mul_le_mul_left _ (mul_pos hp qpos)
  have l := mul_le_mul_of_nonneg_left low (mul_pos hp qpos).le
  change Y ≤ _ at eq
  linarith only [l,le,congrArg (fun x => (q:ℝ)*x) e,
    mul_le_mul_of_nonneg_left eq qpos.le,show Y = F (runA Q 2) from rfl]

end WeaklyModularCurvature.Triples
