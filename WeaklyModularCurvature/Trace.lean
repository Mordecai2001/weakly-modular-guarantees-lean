import WeaklyModularCurvature.Overlaps
import WeaklyModularCurvature.Cut

namespace WeaklyModularCurvature.Interaction
open Finset Completion Prefix
noncomputable section

/-- Each actual greedy singleton run supplies a trace for the rational
overlap bound. The last bit can be set to zero without changing cost. -/
theorem spend_of_run {V : Type} [DecidableEq V] {F : Finset V → ℝ}
    {Q : ℕ → Finset V} {O : Finset V} {N : ℕ} {h β : ℝ}
    (hf : Valid F (4/5) h (1/20) β) (path : Path F Q 1 (N+1))
    (size : O.card = N+1) (norm : F O = 1) :
    ∃ p : List Bool, p.length = N ∧
      Spend (p++[false]) (N+1) 1 (F (runA Q (N+1))) ∧
      (true ∈ p ∨ Disjoint (runA Q N) O) := by
  classical
  let Vt := fun i => F (runA Q i)
  let L := fun i => 1 - Vt i + (1/20)*PoutSum F Q O i
  let s := fun i => decide ((Q i ∩ O).Nonempty)
  have step (i) (hi : i < N+1) :
      4*L i ≤ 5*(Kn Q O i:ℝ)*(Vt (i+1)-Vt i) ∧
      Kn Q O (i+1) = after (Kn Q O i) (s i) ∧
      L (i+1) = L i - (rate20 (s i):ℝ)/20*(Vt (i+1)-Vt i) ∧
      (s i = true ∨ Disjoint (Q i) O) := by
    obtain ⟨a,ha⟩ := card_eq_one.mp (path.size i hi)
    have gainA : Vt (i+1)-Vt i = gain F (runA Q i) a := by
      simp [Vt,runA_succ,ha,gain]
    have g (z) (hz : z ∈ O \ runA Q i) : gain F (runA Q i) z ≤ Vt (i+1)-Vt i := by
      rw [gainA]
      by_cases eq : z = a
      · rw [eq]
      exact path.greedy i hi a (by simp [ha]) z (mem_sdiff.mp hz).2 (by simp [ha,eq])
    have bound := sum_le_sum g
    rw [sum_const,nsmul_eq_mul] at bound
    have cur := curvature_step_credit_run F Q O 1 (N+1) (19/20)
      (runCurvStart_of F Q _ _ _ (by norm_num; exact hf.lo))
      path.size path.dis (by simp [size]) i hi.le
    rw [norm] at cur
    have cmp := hf.gamma (runA Q i) (O \ runA Q i)
      (disjoint_left.mpr fun _ b t => (mem_sdiff.mp t).2 b)
    rw [union_sdiff_self_eq_union] at cmp
    constructor
    · unfold L Vt Kn; unfold Vt at bound
      linarith
    have k := Kn_succ Q O i (path.dis i hi)
    have next : L (i+1) = L i -(Vt (i+1)-Vt i) + 1/20*Pout F Q O i := by
      unfold L; rw [PoutSum_succ]; ring
    by_cases ao : a ∈ O
    · have h : s i = true := by simp [s,ha,ao]
      have po : Pout F Q O i = 0 := by
        have emp : Q i \ O = ∅ := by ext; simp [ha]; grind
        simp [Pout,emp]
      have hit : sn Q O i = 1 := by simp [sn,ha,ao]
      rw [h,next,po]
      refine ⟨by unfold after; simp; omega,?_,.inl rfl⟩
      norm_num [rate20]
    · have h : s i = false := by simp [s,ha,ao]
      have po : Pout F Q O i = Vt (i+1)-Vt i := by
        have one : Q i \ O = {a} := by ext; simp [ha]; grind
        rw [gainA]; simp [Pout,one]
      have hit : sn Q O i = 0 := by simp [sn,ha,ao]
      rw [h,next,po]
      refine ⟨by simp [after,k,hit],?_,.inr (by simp [ha,ao])⟩
      norm_num [rate20]; ring
  have aux (n i : ℕ) (hi : i+n=N) :
      ∃ p : List Bool, p.length = n ∧
      Spend (p++[false]) (Kn Q O i) (L i) (Vt (N+1)-Vt i) ∧
      (true ∈ p ∨ ∀ j, i ≤ j → j < N → Disjoint (Q j) O) := by
    induction n generalizing i with
    | zero =>
      have e : i = N := by omega
      subst i
      have st := (step N (by omega)).1
      exact ⟨[],rfl,by simpa using Spend.pay false _ st (Spend.nil _ _),.inr (by intros; omega)⟩
    | succ n ih =>
      obtain ⟨p,l,cost,hit⟩ := ih (i+1) (by omega)
      obtain ⟨st,k,eq,dis⟩ := step i (by omega)
      rw [k,eq] at cost
      refine ⟨s i::p,by simp [l],?_,?_⟩
      · rw [show Vt (N+1)-Vt i = Vt (i+1)-Vt i+(Vt (N+1)-Vt (i+1)) by ring]
        exact Spend.pay _ _ st cost
      · rcases hit with h|h
        · exact .inl (List.mem_cons_of_mem _ h)
        rcases dis with d|d
        · exact .inl (by simp [d])
        refine .inr (fun j ij jn => ?_)
        rcases eq_or_lt_of_le ij with rfl|lt
        · exact d
        exact h j lt jn
  obtain ⟨p,l,k,d⟩ := aux N 0 (by omega)
  refine ⟨p,l,by simpa [Vt,L,runA,Kn,PoutSum,hf.zero,size] using k,?_⟩
  rcases d with t|t
  · exact .inl t
  right
  suffices ∀ i ≤ N, Disjoint (runA Q i) O from this N le_rfl
  intro i hi
  induction i with
  | zero => simp [runA]
  | succ i ih =>
    rw [runA_succ,disjoint_union_left]
    exact ⟨ih (by omega), t i (by omega) (by omega)⟩

end
end WeaklyModularCurvature.Interaction
