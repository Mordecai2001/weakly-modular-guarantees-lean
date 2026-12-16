import WeaklyModularCurvature.Materialize
import WeaklyModularCurvature.Rescale
import WeaklyModularCurvature.CheckMiddle1
import WeaklyModularCurvature.CheckMiddle2
import WeaklyModularCurvature.CheckMiddle3

noncomputable section
namespace WeaklyModularCurvature.Triples
open Seeds Box
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

theorem usetileMiddle1 (c h : ℝ) (cl : 1/2 ≤ c) (cu : c ≤ 11/20)
    (hl : 31/40 ≤ h) (hu : h ≤ 4/5) :
    ∃ B D, Tile 2 1 c h (2/3) h (5) B D := by
  let s := (c-1/2)/(11/20-1/2)
  let t := (h-31/40)/(4/5-31/40)
  let p : Point tileMiddle1 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileMiddle1]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileMiddle1,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileMiddle1,blend,t]; ring
  have e : (tileMiddle1.k:ℝ)/21000 = 2/3 := by norm_num [tileMiddle1]
  have u : p.val tileMiddle1.U = 5 := by
    rw [Point.vm]; norm_num [p,blend,U,tileMiddle1,middle1_0,middle1_1,middle1_2,middle1_3,s,t] <;> ring
  have z := p.realize tileMiddle1_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩

theorem usetileMiddle2 (c h : ℝ) (cl : 1/2 ≤ c) (cu : c ≤ 11/20)
    (hl : 31/40 ≤ h) (hu : h ≤ 4/5) :
    ∃ B D, Tile 2 2 c h (2/3) h (4*((5+(h-c))/3)) B D := by
  let s := (c-1/2)/(11/20-1/2)
  let t := (h-31/40)/(4/5-31/40)
  let p : Point tileMiddle2 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileMiddle2]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileMiddle2,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileMiddle2,blend,t]; ring
  have e : (tileMiddle2.k:ℝ)/21000 = 2/3 := by norm_num [tileMiddle2]
  have u : p.val tileMiddle2.U = 4*((5+(h-c))/3) := by
    rw [Point.vm]; norm_num [p,blend,U,tileMiddle2,middle2_0,middle2_1,middle2_2,middle2_3,s,t] <;> ring
  have z := p.realize tileMiddle2_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩

theorem usetileMiddle3 (c h : ℝ) (cl : 1/2 ≤ c) (cu : c ≤ 11/20)
    (hl : 31/40 ≤ h) (hu : h ≤ 4/5) :
    ∃ B D, Tile 2 3 c h (2/3) h (6*(5/4+(h-c)/2)) B D := by
  let s := (c-1/2)/(11/20-1/2)
  let t := (h-31/40)/(4/5-31/40)
  let p : Point tileMiddle3 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileMiddle3]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileMiddle3,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileMiddle3,blend,t]; ring
  have e : (tileMiddle3.k:ℝ)/21000 = 2/3 := by norm_num [tileMiddle3]
  have u : p.val tileMiddle3.U = 6*(5/4+(h-c)/2) := by
    rw [Point.vm]; norm_num [p,blend,U,tileMiddle3,middle3_0,middle3_1,middle3_2,middle3_3,s,t] <;> ring
  have z := p.realize tileMiddle3_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩
end WeaklyModularCurvature.Triples
