import WeaklyModularCurvature.Materialize
import WeaklyModularCurvature.Rescale
import WeaklyModularCurvature.CheckLower1
import WeaklyModularCurvature.CheckLower2
import WeaklyModularCurvature.CheckLower3

noncomputable section
namespace WeaklyModularCurvature.Triples
open Seeds Box
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

theorem usetileLower1 (c h : ℝ) (cl : 2/5 ≤ c) (cu : c ≤ 1/2)
    (hl : 3/4 ≤ h) (hu : h ≤ 4/5) :
    ∃ B D, Tile 2 1 c h (2/3) h (5) B D := by
  let s := (c-2/5)/(1/2-2/5)
  let t := (h-3/4)/(4/5-3/4)
  let p : Point tileLower1 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileLower1]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileLower1,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileLower1,blend,t]; ring
  have e : (tileLower1.k:ℝ)/21000 = 2/3 := by norm_num [tileLower1]
  have u : p.val tileLower1.U = 5 := by
    rw [Point.vm]; norm_num [p,blend,U,tileLower1,lower1_0,lower1_1,lower1_2,lower1_3,s,t] <;> ring
  have z := p.realize tileLower1_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩

theorem usetileLower2 (c h : ℝ) (cl : 2/5 ≤ c) (cu : c ≤ 1/2)
    (hl : 3/4 ≤ h) (hu : h ≤ 4/5) :
    ∃ B D, Tile 2 2 c h (2/3) h (4*((5+(h-c))/3)) B D := by
  let s := (c-2/5)/(1/2-2/5)
  let t := (h-3/4)/(4/5-3/4)
  let p : Point tileLower2 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileLower2]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileLower2,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileLower2,blend,t]; ring
  have e : (tileLower2.k:ℝ)/21000 = 2/3 := by norm_num [tileLower2]
  have u : p.val tileLower2.U = 4*((5+(h-c))/3) := by
    rw [Point.vm]; norm_num [p,blend,U,tileLower2,lower2_0,lower2_1,lower2_2,lower2_3,s,t] <;> ring
  have z := p.realize tileLower2_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩

theorem usetileLower3 (c h : ℝ) (cl : 2/5 ≤ c) (cu : c ≤ 1/2)
    (hl : 3/4 ≤ h) (hu : h ≤ 4/5) :
    ∃ B D, Tile 2 3 c h (2/3) h (6*(5/4+(h-c)/2)) B D := by
  let s := (c-2/5)/(1/2-2/5)
  let t := (h-3/4)/(4/5-3/4)
  let p : Point tileLower3 := ⟨s,t,by unfold s; norm_num; linarith,by unfold s; norm_num; linarith,
    by unfold t; norm_num; linarith,by unfold t; norm_num; linarith,by norm_num [tileLower3]⟩
  have a : p.C = c := by norm_num [Point.C,p,tileLower3,blend,s]; ring
  have b : p.H = h := by norm_num [Point.H,p,tileLower3,blend,t]; ring
  have e : (tileLower3.k:ℝ)/21000 = 2/3 := by norm_num [tileLower3]
  have u : p.val tileLower3.U = 6*(5/4+(h-c)/2) := by
    rw [Point.vm]; norm_num [p,blend,U,tileLower3,lower3_0,lower3_1,lower3_2,lower3_3,s,t] <;> ring
  have z := p.realize tileLower3_checked (by rw [u]; linarith)
  rw [a,b,e,u,if_neg (by decide : ¬ (2:ℕ) = 1)] at z
  exact ⟨_,_,z⟩
end WeaklyModularCurvature.Triples
