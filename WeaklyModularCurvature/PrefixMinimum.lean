import WeaklyModularCurvature.Bounds
noncomputable section
namespace WeaklyModularCurvature.Prefix
open Finset Completion
variable {V : Type} [DecidableEq V] [Fintype V] {O : Finset V}
  {q N : ℕ} {g h c β r : ℝ}

/-- Equality of the two minimum problems, including attainment in each
direction. The ambient labeled ground set has space for the reserve. -/
theorem minimum_iff (hq : 0 < q) (size : O.card = q*(N+1))
    (room : 3*(q*(N+1)) ≤ Fintype.card V)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hh : h ≤ 1) (hg : g ≤ 1) (hb : 0 ≤ β)
    (hr : 0 < r) (eq : r = max h (c+(1-c)/q)) (b : ℝ) :
    IsLeast {x : ℝ | ∃ F Q, Valid F g h c β ∧ F O = 1 ∧ Path F Q q (N+1) ∧
      F (runA Q (N+1)) = x} b ↔
    IsLeast {x : ℝ | ∃ F Q, Valid F g h c β ∧ F O = 1 ∧ Path F Q q N ∧
      F (runA Q N)+r*q*mean F (runA Q N) O = x} b := by
  have a := bounds_iff hq size room hc hc1 hh hg hb hr eq b
  constructor
  · rintro ⟨⟨F,Q,hf,f,path,cost⟩,low⟩
    have lo := a.mp (fun G R v n p => low ⟨G,R,v,n,p,rfl⟩)
    have sub : Path F Q q N :=
      ⟨fun i hi => path.size i (by omega),fun i hi => path.dis i (by omega),
       fun i hi => path.greedy i (by omega)⟩
    have u := project path (batch hf path hq hc1 eq) hq hr size
    refine ⟨⟨F,Q,hf,f,sub,le_antisymm (u.trans_eq cost) (lo F Q hf f sub)⟩,?_⟩
    rintro _ ⟨G,R,v,n,p,rfl⟩
    exact lo G R v n p
  rintro ⟨⟨F,Q,hf,f,path,cost⟩,low⟩
  have lo := a.mpr (fun G R v n p => low ⟨G,R,v,n,p,rfl⟩)
  obtain ⟨Z,zs,zd,zo⟩ := reserve path size room
  obtain ⟨G,R,v,o,p,u,_⟩ := complete hf path hq size hc hc1 hh hg hb hr eq Z zs zd zo
  refine ⟨⟨G,R,v,o.trans f,p,le_antisymm (u.trans_eq cost) (lo G R v (o.trans f) p)⟩,?_⟩
  rintro _ ⟨H,S,w,n,t,rfl⟩
  exact lo H S w n t
end WeaklyModularCurvature.Prefix
