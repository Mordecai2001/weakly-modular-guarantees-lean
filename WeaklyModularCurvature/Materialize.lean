import WeaklyModularCurvature.Interpolate
noncomputable section
namespace WeaklyModularCurvature.Triples.Box.Point
open Finset
set_option maxHeartbeats 1800000
variable {m : Box} (p : Point m) {d n x y : ℕ}
lemma valid_row (ok : m.cell d n x y = true) :
    ValidRow d n x y p.C p.H (m.k/21000) (p.val m.U)
      (fun i => p.val (m.B i)) (fun i => p.val (m.D i)) := by
  simp only [cell,Bool.and_eq_true] at ok
  obtain ⟨⟨⟨⟨⟨o,c⟩,b⟩,e⟩,h⟩,l⟩ := ok
  have u := p.c_le c
  simp only [map_sub] at u
  refine ⟨by simpa using p.linear o,by linarith,?_,?_,?_,?_⟩
  · simpa only [map_sub,msum] using p.ratio b
  · simpa only [map_sub,msum] using p.ratio e
  · simpa only [map_sub,map_add,msum] using p.h_le h
  intro i hi k
  have a := List.all_eq_true.mp l i (List.mem_range.mpr hi)
  simp only [k,decide_true,Bool.not_true,Bool.false_or,Bool.and_eq_true] at a
  simpa only [diff,map_sub,marginal] using
    And.intro (p.compare a.1.1) (And.intro (p.compare a.1.2) (p.compare a.2))

lemma read4 (x : Vec) (r : Fin 4 → ℤ) (t d : ℕ)
    (e : ∀ j, 21000*x j = (t:ℤ)*d*r j*m.den) :
    p.val x = t*d*(blend p.s (blend p.t (r 0) (r 1)) (blend p.t (r 2) (r 3))/21000) := by
  have h (j) : (x j:ℝ) = t*d*(r j:ℝ)*m.den/21000 := by
    have u : (21000:ℝ)*x j = t*d*(r j:ℝ)*m.den := by exact_mod_cast e j
    linarith
  rw [vm,h,h,h,h]
  have pd := p.pos
  unfold blend
  field_simp

lemma each {f : Fin 4 → Bool} (h : test f = true) : ∀ i, f i = true := by
  simp only [test,Bool.and_eq_true] at h
  intro i
  fin_cases i
  exact h.1.1.1
  exact h.1.1.2
  exact h.1.2
  exact h.2

theorem realize (ok : m.checked d n) (pos : 0 < p.val m.U) :
    Tile d n p.C p.H (m.k/21000) (if d = 1 then 1 else p.H) (p.val m.U)
      (fun i => p.val (m.B i)) (fun i => p.val (m.D i)) := by
  refine ⟨pos,?_,?_⟩
  · intro t ht
    have q := List.all_eq_true.mp ok.1 t (List.mem_range.mpr (Nat.lt_succ_of_le ht))
    obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp q
    have k := each a
    simp only [Bool.and_eq_true,beq_iff_eq] at k
    refine ⟨?_,?_,?_⟩
    · rw [p.read4 _ (fun j => if d = 1 then 21000 else if j = 0 ∨ j = 2 then m.e else m.f)
        t d (fun j => (k j).1)]
      by_cases hd : d = 1 <;> norm_num [hd,H,blend] <;> ring_nf <;> simp
    · rw [p.read4 _ (fun j => if j = 0 ∨ j = 1 then m.a else m.b) t d (fun j => (k j).2)]
      norm_num [C,blend]; ring_nf; simp
    · intro i hi l
      have v := List.all_eq_true.mp b i (List.mem_range.mpr hi)
      simp only [l,decide_true,Bool.not_true,Bool.false_or] at v
      have u := each v
      let w := diff d n (stop d n t) i m.B
      let z : Vec := fun _ => m.den
      have eq : p.val z = 1 := by
        rw [vm]; unfold z blend; exact (div_eq_iff p.pos.ne').mpr (by ring)
      have u1 : lin 1 1 w z = true := by
        have a (j) : w j ≤ z j := of_decide_eq_true (Bool.and_eq_true_iff.mp (u j)).1
        simp [lin,test,a]
      have up : p.val w ≤ 1 := by simpa [eq] using p.linear u1
      have same (ti : t = i) : w = z := by
        funext j
        simpa [ti,w,z] using (Bool.and_eq_true_iff.mp (u j)).2
      have e : marginal d n (stop d n t) i (fun j => p.val (m.B j)) = p.val w :=
        (map_sub _ _ _).symm
      rw [e]
      exact ⟨up,fun ti => by rw [same ti,eq]⟩
  intro x hx y hy sub
  have k := List.all_eq_true.mp (ok.2 x hx) y (List.mem_range.mpr hy)
  have a : ((List.range n).all fun i => decide (coord d n x i ≤ coord d n y i)) = true :=
    List.all_eq_true.mpr (fun i hi => decide_eq_true (sub i (List.mem_range.mp hi)))
  apply p.valid_row
  simpa [a] using k
end WeaklyModularCurvature.Triples.Box.Point
