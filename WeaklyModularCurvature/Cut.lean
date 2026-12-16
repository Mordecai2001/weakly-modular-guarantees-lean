import WeaklyModularCurvature.Relabel

noncomputable section
open Finset
namespace WeaklyModularCurvature.Prefix
open Completion
variable {V : Type} [DecidableEq V] {F : Finset V → ℝ}
    {Q : ℕ → Finset V} {O : Finset V} {g h c β r : ℝ} {q N : ℕ}

structure Path (F : Finset V → ℝ) (Q : ℕ → Finset V) (q N : ℕ) : Prop where
  size : ∀ i < N, (Q i).card = q
  dis : ∀ i < N, Disjoint (Q i) (runA Q i)
  greedy : ∀ i < N, ∀ a ∈ Q i, ∀ z, z ∉ runA Q i → z ∉ Q i →
    gain F (runA Q i) z ≤ gain F (runA Q i) a

def mean (F : Finset V → ℝ) (A O : Finset V) :=
  (∑ z ∈ O \ A, gain F A z)/((O \ A).card:ℝ)

lemma remaining (path : Path F Q q N) (size : O.card = q*(N+1)) (i) (hi : i ≤ N) :
    (N+1-i)*q ≤ (O \ runA Q i).card := by
  have a := card_sdiff_add_card_inter O (runA Q i)
  have b : (O ∩ runA Q i).card ≤ (runA Q i).card := card_le_card inter_subset_right
  rw [card_runA Q q N path.size path.dis i hi] at b
  rw [size,mul_comm] at a
  rw [Nat.sub_mul]; omega

lemma batch (hf : Valid F g h c β) (path : Path F Q q N)
    (hq : 0 < q) (hc : c ≤ 1) (hr : r = max h (c+(1-c)/q)) :
    RunSupermodRatio F Q N r := by
  have step : RunCurvStart F Q q N (1-c) := by
    intro i _ t _ B u v _
    rw [sub_sub_cancel]
    exact hf.lo _ _ _ u v
  have a := supermod_floor_run F Q q N q (1-c) (by linarith) hq
    (by omega) step path.size path.dis
  rw [sub_sub_cancel] at a
  rw [hr]
  rcases le_total h (c+(1-c)/q) with H|H
  · rwa [max_eq_right H]
  rw [max_eq_left H]
  exact fun i hi => hf.eta _ _ (path.dis i hi).symm

lemma charged (path : Path F Q q N) (pay : RunSupermodRatio F Q N r)
    (hq : 0 < q) (hr : 0 < r) (i) (hi : i < N) (n : ℝ) (hn : 0 < n)
    (rem : n*q ≤ ((O \ runA Q i).card:ℝ)) :
    let a := (F (runA Q (i+1))-F (runA Q i))/(r*q)
    mm F Q i ≤ a ∧ n*mean F (runA Q i) O ≤ a+(n-1)*mm F Q i := by
  intro a
  let D := O \ runA Q i
  let f := gain F (runA Q i)
  have hq' : (0:ℝ) < q := by exact_mod_cast hq
  have ne : (Q i).Nonempty := card_pos.mp (by rw [path.size i hi]; exact hq)
  have paid : ∑ x ∈ Q i, f x ≤ (Q i).card*a := by
    rw [path.size i hi]
    apply le_of_mul_le_mul_left _ hr
    have eq : r*(q*a) = F (runA Q (i+1))-F (runA Q i) := by unfold a; field_simp
    rw [eq]; exact pay i hi
  have out (x) (hx : x ∈ D) (ho : x ∉ Q i) : f x ≤ mm F Q i := by
    rw [mm,dif_pos ne]
    exact le_inf' ne _ (fun y hy => path.greedy i hi y hy x (mem_sdiff.mp hx).2 ho)
  have e := excess D (Q i) f _ _ (mm_le F Q i) out paid
  have low : mm F Q i ≤ a := by
    have l := (sum_le_sum (s := Q i) (fun x hx => mm_le F Q i x hx)).trans paid
    rw [sum_const,nsmul_eq_mul,path.size i hi] at l
    exact le_of_mul_le_mul_left l hq'
  rw [path.size i hi] at e
  have hd : (0:ℝ) < D.card := lt_of_lt_of_le (mul_pos hn hq') rem
  refine ⟨low,mean_le _ _ _ _ _ _ hq' rem ?_ low hn.le⟩
  change (D.card:ℝ)*((∑ x ∈ D, f x)/D.card - mm F Q i) ≤ _
  rw [mul_sub,mul_div_cancel₀ _ hd.ne']
  exact e

/-- Restriction direction of the prefix formula. -/
theorem project (path : Path F Q q (N+1)) (pay : RunSupermodRatio F Q (N+1) r)
    (hq : 0 < q) (hr : 0 < r) (size : O.card = q*(N+1)) :
    F (runA Q N)+r*q*mean F (runA Q N) O ≤ F (runA Q (N+1)) := by
  have rem : (1:ℝ)*q ≤ ((O \ runA Q N).card:ℝ) := by
    exact_mod_cast (by simpa [Kn] using Kn_ge Q O q (N+1) size path.size path.dis N (by omega) :
      1*q ≤ (O \ runA Q N).card)
  have u := (charged path pay hq hr N (by omega) 1 one_pos rem).2
  simp only [one_mul,sub_self,zero_mul,add_zero] at u
  linarith [(le_div_iff₀ (by positivity : 0 < r*(q:ℝ))).mp u]

/-- Starting from any valid labeled prefix, find a legal price with no
larger objective. A nonterminal cut gives strict improvement. -/
theorem cut (path : Path F Q q N) (pay : RunSupermodRatio F Q N r)
    (hq : 0 < q) (hr : 0 < r) (size : O.card = q*(N+1)) :
    ∃ j ≤ N, (∀ i < j, ∀ a ∈ Q i, mean F (runA Q j) O ≤ gain F (runA Q i) a) ∧
      let cost := F (runA Q j)+r*q*((N+1-j:ℕ):ℝ)*mean F (runA Q j) O
      let total := F (runA Q N)+r*q*mean F (runA Q N) O
      cost ≤ total ∧ (j = N ∨ cost < total) := by
  let μ := fun i => mean F (runA Q i) O
  let C := fun i : ℕ => F (runA Q i)/(r*q)
  have step (i) (hi : i < N) : mm F Q (N-(i+1)) ≤ C (N-i)-C (N-(i+1)) ∧
      ((i:ℝ)+2)*μ (N-(i+1)) ≤ C (N-i)-C (N-(i+1))+((i:ℝ)+1)*mm F Q (N-(i+1)) := by
    have d := remaining path size (N-(i+1)) (by omega)
    rw [show N+1-(N-(i+1))=i+2 by omega] at d
    have w := charged path pay hq hr (N-(i+1)) (by omega) (i+2) (by positivity)
      (show ((i:ℝ)+2)*q ≤ _ from (by exact_mod_cast d))
    dsimp only at w
    rw [show N-(i+1)+1=N-i by omega, sub_div,show (i:ℝ)+2-1=i+1 by ring] at w
    exact w
  let P : Prices N := {
    paid := fun i => C (N-i)-C (N-(i+1))
    low := fun i => mm F Q (N-(i+1))
    mean := fun i => μ (N-i)
    total := fun i => C N-C (N-i)+μ N
    terminal := by simp
    add := by intros; ring
    covers := fun i hi => (step i hi).1
    avg := fun i hi => (step i hi).2 }
  obtain ⟨u,hu,leg,bound,hstrict⟩ := repair P N le_rfl
  refine ⟨N-u,by omega,?_,?_⟩
  · intro i hi x hx
    have l := leg (N-(i+1)) (by omega) (by omega)
    change μ (N-u) ≤ mm F Q (N-(N-(i+1)+1)) at l
    rw [show N-(N-(i+1)+1)=i by omega] at l
    exact l.trans (mm_le F Q i x hx)
  · dsimp only
    rw [show N+1-(N-u) = u+1 by omega]
    push_cast
    by_cases e : u = 0
    · simp [e]
    have z := hstrict.resolve_left e
    change 0 < C N-C (N-u)+μ N-((u:ℝ)+1)*μ (N-u) at z
    unfold C μ at z
    have p : 0 < r*(q:ℝ) := by positivity
    field_simp at z
    exact ⟨by linarith,Or.inr (by linarith)⟩

end WeaklyModularCurvature.Prefix
