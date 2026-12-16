import WeaklyModularCurvature.Attainment
import WeaklyModularCurvature.Clipped
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset Completion Prefix
set_option maxHeartbeats 1400000
variable {q N : ℕ} {c h β g G r : ℝ}

lemma geo_clip (hq : 2 ≤ q) (gp : 0 < G) (gu : G ≤ 4/5) (gg : g ≤ G)
    (cl : 2/5 ≤ c) (cu : c ≤ 1) (hp : 0 < h) (hu : h ≤ 29/35)
    (hb : 1/3 ≤ β) (bu : β ≤ 1) (req : r = max h (c+(1-c)/q))
    (fl : (q*(N+1):ℕ)*(1-β) ≤ G*((q*(N+1):ℕ)-β))
    (cond : r ≤ (1-G*(r-c)/(N+1:ℝ))^N) :
    SharpAt q (N+1) g h c β G r := by
  have qp : 0 < q := by omega
  obtain ⟨b,u,v,top,hr,_⟩ := slope qp cu (by linarith) req
  have rp := hp.trans_le hr
  have hf : c*(q-1:ℝ) ≤ r*q-1 := by
    have t : c+(1-c)/q ≤ r := req.symm ▸ le_max_right _ _
    have y := (div_le_iff₀ (by positivity : (0:ℝ)<q)).mp (show (1-c)/q ≤ r-c by linarith)
    linarith
  let z := 1-G*(r-c)/(N+1:ℝ)
  have zp : 0 ≤ z := by
    unfold z; rw [sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have zu : z ≤ 1 := sub_le_self _ (div_nonneg (mul_nonneg gp.le
    (sub_nonneg.mpr (u.trans v))) (by positivity))
  let y := fun i => G*r/(N+1:ℝ)*∑ j ∈ range i, z^j
  have step (i : ℕ) (hi : i < N+1) :
      y (i+1) = y i + G*r/((N+1:ℕ):ℝ) * Clipped.rate (1-c/r) r y i := by
    have rel : 1-(1-c/r)*y i = z^i := by
      have e : (1-c/r)*(G*r/(N+1:ℝ)) = 1-z := by unfold z; field_simp; ring
      unfold y
      rw [← mul_assoc,e]
      linarith [mul_geom_sum z i]
    rw [Clipped.rate,rel,max_eq_left (cond.trans (pow_le_pow_of_le_one zp zu (by omega : i ≤ N)))]
    unfold y; rw [sum_range_succ,Nat.cast_add,Nat.cast_one,mul_add]
  obtain ⟨F,Q,O,m,inv,lo,ga,eta,size,goal,_,qs,qd,qg,cost⟩ :=
    Clipped.attained_of_steps hq (Nat.succ_pos N) gp (by linarith) rp top (by linarith) hf
      (by linarith) bu fl y (by simp [y]) step
  refine ⟨JT.Item q (N+1),inferInstance,inferInstance,F,Q,O,
    weaker (G := G) ⟨m.1,m.2,lo,inv,ga,?_⟩ gg,size,goal,⟨qs,qd,qg⟩,?_⟩
  · intro S T dis
    exact (mul_le_mul_of_nonneg_right hr (sum_nonneg
      (fun _ _ => gain_nonneg F m.2 _ _))).trans (eta S T dis)
  rw [cost _ le_rfl,geometric,Nat.cast_add,Nat.cast_one]

lemma geo_pos (N : ℕ) (gp : 0 < G) (gu : G ≤ 4/5) (rp : 0 < r) (ru : r ≤ 1)
    (cl : 0 ≤ c) : 0 < geometric (N+1) G r c := by
  rw [geometric,Nat.cast_add,Nat.cast_one]
  have z : 0 < 1-G*(r-c)/(N+1:ℝ) := by
    rw [sub_pos,div_lt_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  exact mul_pos (by positivity) (sum_pos (fun i _ => pow_pos z _) (nonempty_range_iff.mpr (by omega)))
end WeaklyModularCurvature.Triples
