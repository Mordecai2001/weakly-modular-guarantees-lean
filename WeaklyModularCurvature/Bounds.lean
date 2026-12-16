import WeaklyModularCurvature.Projection

noncomputable section
open Finset
namespace WeaklyModularCurvature.Prefix
open Completion
variable {V : Type} [DecidableEq V] [Fintype V]
    {F : Finset V → ℝ} {Q : ℕ → Finset V} {O : Finset V} {g h c β r : ℝ} {q N : ℕ}

lemma reserve (path : Path F Q q N) (size : O.card = q*(N+1))
    (room : 3*(q*(N+1)) ≤ Fintype.card V) :
    ∃ Z : ℕ → Finset V, (∀ i ≤ N, (Z i).card = q) ∧
      (∀ i ≤ N, Disjoint (Z i) (runA Z i)) ∧
      ∀ i ≤ N, Disjoint (Z i) (runA Q N ∪ O) := by
  let D := (runA Q N ∪ O)ᶜ
  have cap : Fintype.card (Fin (N+1) × Fin q) ≤ Fintype.card ↥D := by
    simp only [D,Fintype.card_prod,Fintype.card_fin,Fintype.card_coe,card_compl]
    have a := card_union_le (runA Q N) O
    rw [card_runA Q q N path.size path.dis N le_rfl,size,mul_comm N q] at a
    rw [mul_comm (N+1) q]
    rw [Nat.mul_succ] at a room ⊢
    omega
  obtain ⟨e⟩ := Function.Embedding.nonempty_of_card_le cap
  let f := e.trans (Function.Embedding.subtype (· ∈ D))
  let Z := fun i : ℕ => if hi : i ≤ N then
    univ.image (fun a : Fin q => f (⟨i,by omega⟩,a)) else ∅
  have mem (i) (hi : i ≤ N) (a) : a ∈ Z i ↔ ∃ t, f (⟨i,by omega⟩,t) = a := by simp [Z,hi]
  refine ⟨Z,?_,?_,?_⟩
  · intro i hi
    have inj : Function.Injective (fun a : Fin q => f (⟨i,by omega⟩,a)) :=
      fun _ _ h => (Prod.mk.inj (f.injective h)).2
    simp [Z,hi,card_image_of_injective _ inj]
  · intro i hi
    suffices ∀ j ≤ i, Disjoint (Z i) (runA Z j) from this i le_rfl
    intro j hj
    induction j with
    | zero => simp [runA]
    | succ j ih =>
      rw [runA_succ,disjoint_union_right]
      refine ⟨ih (by omega),disjoint_left.mpr ?_⟩
      intro a ha hb
      obtain ⟨t,rfl⟩ := (mem i hi a).mp ha
      obtain ⟨s,h⟩ := (mem j (by omega) _).mp hb
      have := congrArg Fin.val (Prod.mk.inj (f.injective h)).1
      simp only at this
      omega
  · intro i hi
    apply disjoint_left.mpr
    intro a ha
    obtain ⟨t,rfl⟩ := (mem i hi a).mp ha
    exact mem_compl.mp (e (⟨i,by omega⟩,t)).property

/-- With a ground set large enough for unused labels, full costs and
prefix costs have precisely the same lower bounds. The comparison set is
fixed throughout, and need not be optimal. -/
theorem bounds_iff (hq : 0 < q) (size : O.card = q*(N+1))
    (room : 3*(q*(N+1)) ≤ Fintype.card V)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hh : h ≤ 1) (hg : g ≤ 1) (hb : 0 ≤ β)
    (hr : 0 < r) (eq : r = max h (c+(1-c)/q)) (b : ℝ) :
    (∀ F Q, Valid F g h c β → F O = 1 → Path F Q q (N+1) → b ≤ F (runA Q (N+1))) ↔
    (∀ F Q, Valid F g h c β → F O = 1 → Path F Q q N →
      b ≤ F (runA Q N)+r*q*mean F (runA Q N) O) := by
  constructor
  · intro lo F Q hf f path
    obtain ⟨Z,zs,zd,zo⟩ := reserve path size room
    obtain ⟨G,R,vg,go,run,le,_⟩ := complete hf path hq size hc hc1 hh hg hb hr eq Z zs zd zo
    exact (lo G R vg (go.trans f) run).trans le
  · intro lo F Q hf f path
    have sub : Path F Q q N :=
      ⟨fun i hi => path.size i (by omega),fun i hi => path.dis i (by omega),
       fun i hi => path.greedy i (by omega)⟩
    exact (lo F Q hf f sub).trans (project path (batch hf path hq hc1 eq) hq hr size)

theorem price_at_minimum (hf : Valid F g h c β) (path : Path F Q q N)
    (hq : 0 < q) (size : O.card = q*(N+1)) (room : 3*(q*(N+1)) ≤ Fintype.card V)
    (hc : 0 ≤ c) (hc1 : c ≤ 1) (hh : h ≤ 1) (hg : g ≤ 1) (hb : 0 ≤ β)
    (hr : 0 < r) (eq : r = max h (c+(1-c)/q)) (norm : F O = 1)
    (best : ∀ G R, Valid G g h c β → G O = 1 → Path G R q N →
      F (runA Q N)+r*q*mean F (runA Q N) O ≤ G (runA R N)+r*q*mean G (runA R N) O) :
    ∀ i < N, ∀ a ∈ Q i, mean F (runA Q N) O ≤ gain F (runA Q i) a := by
  obtain ⟨Z,zs,zd,zo⟩ := reserve path size room
  obtain ⟨G,R,vg,go,run,_,strict⟩ := complete hf path hq size hc hc1 hh hg hb hr eq Z zs zd zo
  exact strict.resolve_left (not_lt.mpr ((bounds_iff hq size room hc hc1 hh hg hb hr eq _).mpr
    best G R vg (go.trans norm) run))

end WeaklyModularCurvature.Prefix
