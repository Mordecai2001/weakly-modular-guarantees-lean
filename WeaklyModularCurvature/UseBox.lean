import WeaklyModularCurvature.Materialize
import WeaklyModularCurvature.Rescale
import WeaklyModularCurvature.CheckBox1
import WeaklyModularCurvature.CheckBox2
import WeaklyModularCurvature.CheckBox3

noncomputable section
namespace WeaklyModularCurvature.Triples
open Seeds Box
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

theorem usetileBox1 (c h : ℝ) (cl : 2/5 ≤ c) (cu : c ≤ 3/5)
    (hl : 4/5 ≤ h) (hu : h ≤ 29/35) :
    ∃ B D, Tile 2 1 c h (2/3) h (5) B D := by
  let s := (c-2/5)/(3/5-2/5)
  let t := (h-4/5)/(29/35-4/5)
  let p : Point tileBox1 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileBox1]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileBox1,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileBox1,blend,t]; ring
  have e : (tileBox1.k:ℝ)/21000 = 2/3 := by norm_num [tileBox1]
  have u : p.val tileBox1.U = 5 := by
    rw [Point.vm]; norm_num [p,blend,U,tileBox1,box1_0,box1_1,box1_2,box1_3,s,t] <;> ring
  have z := p.realize tileBox1_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩

theorem usetileBox2 (c h : ℝ) (cl : 2/5 ≤ c) (cu : c ≤ 3/5)
    (hl : 4/5 ≤ h) (hu : h ≤ 29/35) :
    ∃ B D, Tile 2 2 c h (2/3) h (4*((5+(h-c))/3)) B D := by
  let s := (c-2/5)/(3/5-2/5)
  let t := (h-4/5)/(29/35-4/5)
  let p : Point tileBox2 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileBox2]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileBox2,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileBox2,blend,t]; ring
  have e : (tileBox2.k:ℝ)/21000 = 2/3 := by norm_num [tileBox2]
  have u : p.val tileBox2.U = 4*((5+(h-c))/3) := by
    rw [Point.vm]; norm_num [p,blend,U,tileBox2,box2_0,box2_1,box2_2,box2_3,s,t] <;> ring
  have z := p.realize tileBox2_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩

theorem usetileBox3 (c h : ℝ) (cl : 2/5 ≤ c) (cu : c ≤ 3/5)
    (hl : 4/5 ≤ h) (hu : h ≤ 29/35) :
    ∃ B D, Tile 2 3 c h (2/3) h (6*(5/4+(h-c)/2)) B D := by
  let s := (c-2/5)/(3/5-2/5)
  let t := (h-4/5)/(29/35-4/5)
  let p : Point tileBox3 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileBox3]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileBox3,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileBox3,blend,t]; ring
  have e : (tileBox3.k:ℝ)/21000 = 2/3 := by norm_num [tileBox3]
  have u : p.val tileBox3.U = 6*(5/4+(h-c)/2) := by
    rw [Point.vm]; norm_num [p,blend,U,tileBox3,box3_0,box3_1,box3_2,box3_3,s,t] <;> ring
  have z := p.realize tileBox3_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩
end WeaklyModularCurvature.Triples
