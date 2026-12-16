import WeaklyModularCurvature.Materialize
import WeaklyModularCurvature.Rescale
import WeaklyModularCurvature.CheckOne1
import WeaklyModularCurvature.CheckOne2
import WeaklyModularCurvature.CheckOne3

noncomputable section
namespace WeaklyModularCurvature.Triples
open Seeds Box
set_option maxHeartbeats 3500000
set_option maxRecDepth 8000

theorem usetileOne1 : SeedOne 1 (29/35) (2/3) (2/5) := by
  let p : Point tileOne1 := ⟨0,0,le_rfl,by norm_num,le_rfl,by norm_num,by norm_num [tileOne1]⟩
  have u : p.val tileOne1.U = ((1:ℕ):ℝ)/(2/5) := by
    rw [Point.vm]; norm_num [p,blend,U,tileOne1,one1]
  have t := p.realize tileOne1_checked (by rw [u]; norm_num)
  have a : p.C = 2/5 := by norm_num [Point.C,p,tileOne1,blend]
  have b : p.H = 29/35 := by norm_num [Point.H,p,tileOne1,blend]
  have e : (tileOne1.k:ℝ)/21000 = 2/3 := by norm_num [tileOne1]
  rw [a,b,e,u,if_pos rfl] at t
  refine ⟨_,_,t,?_⟩
  intro x hx
  change x < 4 at hx
  interval_cases x <;> norm_num [Point.vm,p,blend,B,D,Seed.D,Seed.B,Seed.C,tileOne1,one1]

theorem usetileOne2 : SeedOne 2 (29/35) (2/3) (808/1469) := by
  let p : Point tileOne2 := ⟨0,0,le_rfl,by norm_num,le_rfl,by norm_num,by norm_num [tileOne2]⟩
  have u : p.val tileOne2.U = ((2:ℕ):ℝ)/(808/1469) := by
    rw [Point.vm]; norm_num [p,blend,U,tileOne2,one2]
  have t := p.realize tileOne2_checked (by rw [u]; norm_num)
  have a : p.C = 2/5 := by norm_num [Point.C,p,tileOne2,blend]
  have b : p.H = 29/35 := by norm_num [Point.H,p,tileOne2,blend]
  have e : (tileOne2.k:ℝ)/21000 = 2/3 := by norm_num [tileOne2]
  rw [a,b,e,u,if_pos rfl] at t
  refine ⟨_,_,t,?_⟩
  intro x hx
  change x < 8 at hx
  interval_cases x <;> norm_num [Point.vm,p,blend,B,D,Seed.D,Seed.B,Seed.C,tileOne2,one2]

theorem usetileOne3 : SeedOne 3 (413/500) (2/3) (225/353) := by
  let p : Point tileOne3 := ⟨0,0,le_rfl,by norm_num,le_rfl,by norm_num,by norm_num [tileOne3]⟩
  have u : p.val tileOne3.U = ((3:ℕ):ℝ)/(225/353) := by
    rw [Point.vm]; norm_num [p,blend,U,tileOne3,one3]
  have t := p.realize tileOne3_checked (by rw [u]; norm_num)
  have a : p.C = 2/5 := by norm_num [Point.C,p,tileOne3,blend]
  have b : p.H = 413/500 := by norm_num [Point.H,p,tileOne3,blend]
  have e : (tileOne3.k:ℝ)/21000 = 2/3 := by norm_num [tileOne3]
  rw [a,b,e,u,if_pos rfl] at t
  refine ⟨_,_,t,?_⟩
  intro x hx
  change x < 16 at hx
  interval_cases x <;> norm_num [Point.vm,p,blend,B,D,Seed.D,Seed.B,Seed.C,tileOne3,one3]

theorem usetileOne3B : SeedOne 3 (29/35) (13/20) (1485/2327) := by
  let p : Point tileOne3B := ⟨0,0,le_rfl,by norm_num,le_rfl,by norm_num,by norm_num [tileOne3B]⟩
  have u : p.val tileOne3B.U = ((3:ℕ):ℝ)/(1485/2327) := by
    rw [Point.vm]; norm_num [p,blend,U,tileOne3B,one3b]
  have t := p.realize tileOne3B_checked (by rw [u]; norm_num)
  have a : p.C = 2/5 := by norm_num [Point.C,p,tileOne3B,blend]
  have b : p.H = 29/35 := by norm_num [Point.H,p,tileOne3B,blend]
  have e : (tileOne3B.k:ℝ)/21000 = 13/20 := by norm_num [tileOne3B]
  rw [a,b,e,u,if_pos rfl] at t
  refine ⟨_,_,t,?_⟩
  intro x hx
  change x < 16 at hx
  interval_cases x <;> norm_num [Point.vm,p,blend,B,D,Seed.D,Seed.B,Seed.C,tileOne3B,one3b]
end WeaklyModularCurvature.Triples
