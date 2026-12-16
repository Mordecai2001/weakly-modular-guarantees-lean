import WeaklyModularCurvature.Cut

noncomputable section
open Finset
namespace WeaklyModularCurvature.Prefix
open Completion
variable {V : Type} [DecidableEq V] {F : Finset V → ℝ}
    {Q : ℕ → Finset V} {O : Finset V} {g h c β r : ℝ} {q N : ℕ}

lemma grows (Q : ℕ → Finset V) : Monotone (runA Q) :=
  monotone_nat_of_le_succ (fun _ => subset_union_left)

lemma past_mem (Q : ℕ → Finset V) (i j) (e : i < j) : Q i ⊆ runA Q j :=
  Subset.trans (show Q i ⊆ runA Q (i+1) from subset_union_right) (grows Q e)

lemma slope (hq : 0 < q) (hc : c ≤ 1) (hh : h ≤ 1) (eq : r = max h (c+(1-c)/q)) :
    ∃ b : ℝ, c ≤ b ∧ b ≤ r ∧ r ≤ 1 ∧ h ≤ r ∧ b*q+(1-b) = r*q := by
  have pos : (0:ℝ) < q := by exact_mod_cast hq
  have high : h ≤ r := eq.symm ▸ le_max_left _ _
  have low : c+(1-c)/q ≤ r := eq.symm ▸ le_max_right _ _
  have top : r ≤ 1 := by
    rw [eq]
    exact max_le hh (by
      have : (1-c)/q ≤ 1-c := div_le_self (by linarith) (by exact_mod_cast hq)
      linarith)
  by_cases e : q = 1
  · simp [e] at low
    exact ⟨c,le_rfl,by linarith,top,high,by rw [e]; push_cast; linarith⟩
  have p : 0 < (q:ℝ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < q by omega))
  have d := (div_le_iff₀ pos).mp (show (1-c)/q ≤ r-c by linarith)
  exact ⟨(r*q-1)/(q-1), (le_div_iff₀ p).mpr (by linarith),
    (div_le_iff₀ p).mpr (by linarith),top,high,by field_simp; ring⟩

/-- The reserve supplies names only. They can have arbitrary gains in F.
No symmetry of the input function or completion map is assumed. -/
theorem complete [Fintype V] (hf : Valid F g h c β) (path : Path F Q q N)
    (hq : 0 < q) (size : O.card = q*(N+1)) (hc : 0 ≤ c) (hc1 : c ≤ 1)
    (hh : h ≤ 1) (hg : g ≤ 1) (hb : 0 ≤ β)
    (hr : 0 < r) (eq : r = max h (c+(1-c)/q))
    (Z : ℕ → Finset V) (zs : ∀ i ≤ N, (Z i).card = q)
    (zd : ∀ i ≤ N, Disjoint (Z i) (runA Z i))
    (out : ∀ i ≤ N, Disjoint (Z i) (runA Q N ∪ O)) :
    ∃ G R, Valid G g h c β ∧ G O = F O ∧ Path G R q (N+1) ∧
      let cost := G (runA R (N+1))
      let total := F (runA Q N)+r*q*mean F (runA Q N) O
      cost ≤ total ∧ (cost < total ∨
        ∀ i < N, ∀ a ∈ Q i, mean F (runA Q N) O ≤ gain F (runA Q i) a) := by
  obtain ⟨j,hj,high,bound,strict⟩ := cut path (batch hf path hq hc1 eq) hq hr size
  let A := runA Q j
  let D := O \ A
  let K := A ∪ O
  have nd : D.Nonempty := card_pos.mp (lt_of_lt_of_le (Nat.mul_pos (by omega) hq)
    (remaining path size j hj))
  have ad : Disjoint A D := disjoint_left.mpr (fun _ ha hd => (mem_sdiff.mp hd).2 ha)
  obtain ⟨H,_,hv,_,goal,fixed,av,dom,_⟩ := average hf A D ad nd
  let T := fun B => H (B ∩ K)
  have tv : Valid T g h c β := restrict hv K
  let p := mean F A O
  have hp : 0 ≤ p := div_nonneg (sum_nonneg (fun _ _ => gain_nonneg F hf.mono _ _)) (by positivity)
  let R := fun i => if i < j then Q i else Z i
  have pre (i) (hi : i ≤ j) : runA R i = runA Q i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [runA_succ,ih (by omega),show R i = Q i by simp [R,show i < j by omega]]; rfl
  have zk (i) (hi : i ≤ N) : Disjoint (Z i) K :=
    (out i hi).mono_right (union_subset_union (grows Q hj) (Subset.refl _))
  have tail (i) (ij : j ≤ i) (hi : i ≤ N+1) : runA R i ∩ K = A := by
    induction i,ij using Nat.le_induction with
    | base => rw [pre _ le_rfl]; exact inter_eq_left.mpr subset_union_left
    | succ i h ih =>
      rw [runA_succ,union_inter_distrib_right,ih (by omega),show R i = Z i by simp [R,not_lt.mpr h],
        disjoint_iff_inter_eq_empty.mp (zk i (by omega)),union_empty]
  have contain (i) (hi : i ≤ N+1) : runA R i ⊆ A ∪ runA Z i := by
    induction i with
    | zero => exact empty_subset _
    | succ i ih =>
      rw [runA_succ,runA_succ]
      apply union_subset
      · exact Subset.trans (ih (by omega)) (union_subset_union (Subset.refl _) subset_union_left)
      by_cases e : i < j
      · rw [show R i = Q i by simp [R,e]]
        exact Subset.trans (past_mem Q _ _ e) subset_union_left
      rw [show R i = Z i by simp [R,e]]
      exact Subset.trans subset_union_right subset_union_right
  have dis (i) (hi : i < N+1) : Disjoint (R i) (runA R i) := by
    by_cases e : i < j
    · rw [pre i e.le,show R i = Q i by simp [R,e]]
      exact path.dis i (by omega)
    rw [show R i = Z i by simp [R,e]]
    exact (disjoint_union_right.mpr ⟨(zk i (by omega)).mono_right subset_union_left,
      zd i (by omega)⟩).mono_right (contain i hi.le)
  have sz (i) (hi : i < N+1) : (R i).card = q := by
    unfold R; split
    · exact path.size i (by omega)
    exact zs i (by omega)
  have dummy (B : Finset V) (z) (nz : z ∉ K) : gain T B z = 0 := by
    have e : insert z B ∩ K = B ∩ K := by ext; simp; grind
    simp [T,gain,e]
  have hit (i) (hi : i < j) (a) (ha : a ∈ R i) :
      gain T (runA R i) a = gain F (runA Q i) a := by
    have sub : runA Q i ⊆ A := grows Q hi.le
    have u : insert a (runA Q i) ⊆ A := insert_subset (past_mem Q _ _ hi (by simpa [R,hi] using ha)) sub
    rw [pre i hi.le,gain,gain]
    unfold T
    rw [inter_eq_left.mpr (Subset.trans u subset_union_left),
      inter_eq_left.mpr (Subset.trans sub subset_union_left),fixed _ u,fixed _ sub]
  obtain ⟨b,cb,br,rt,ht,full⟩ := slope hq hc1 hh eq
  have preserve : T (runA R j) = F A := by
    unfold T; rw [tail _ le_rfl (by omega),fixed _ (Subset.refl _)]
  obtain ⟨G,vg,go,_,cost,greedy⟩ := suffix T R O q j (N+1) p b r (by omega)
    tv hp hc cb br rt ht hg hb hq full
    (fun i hi => sz i (mem_Ico.mp hi).2)
    (by
      intro i hi
      obtain ⟨u,v⟩ := mem_Ico.mp hi
      rw [show R i = Z i by simp [R,not_lt.mpr u]]
      exact ((zk i (by omega)).mono_right subset_union_right).symm)
    (fun i k ik hk => (dis k hk).symm.mono_left (grows R ik))
    (fun i k ki _ => past_mem R _ _ ki)
    (by unfold T; rw [tail _ (by omega) le_rfl,tail _ le_rfl (by omega)])
    (by
      intro i _ k hk a ha
      obtain ⟨u,v⟩ := mem_Ico.mp hk
      rw [show R k = Z k by simp [R,not_lt.mpr u]] at ha
      exact dummy _ a (disjoint_left.mp (zk k (by omega)) ha))
    (by
      intro i hi a ha; rw [hit i hi a ha]; exact high i hi a (by simpa [R,hi] using ha))
    (by
      intro i hi a ha z hz zo
      rw [hit i hi a ha]
      rw [pre i hi.le] at hz ⊢
      simp only [R,if_pos hi] at ha zo
      by_cases inz : z ∈ K
      · have sub : runA Q i ⊆ A := grows Q hi.le
        have sub' : runA Q i ⊆ K := Subset.trans sub subset_union_left
        obtain ⟨t,ht',le⟩ := dom _ sub z
        have e : gain T (runA Q i) z = gain H (runA Q i) z := by
          unfold gain T
          rw [inter_eq_left.mpr (insert_subset inz sub'),inter_eq_left.mpr sub']
        rw [e]
        apply le.trans
        rcases ht' with rfl|⟨_,hd⟩
        · exact path.greedy i (by omega) a ha _ hz zo
        exact path.greedy i (by omega) a ha t
          (fun h => (mem_sdiff.mp hd).2 (sub h)) (fun h => (mem_sdiff.mp hd).2 (past_mem Q _ _ hi h))
      rw [dummy _ _ inz]
      exact gain_nonneg F hf.mono _ _)
    (by
      intro i hi z hz
      obtain ⟨u,v⟩ := mem_Ico.mp hi
      by_cases inz : z ∈ K
      · have za : z ∉ A := fun h => hz (grows R u (by rw [pre j le_rfl]; exact h))
        have hd : z ∈ D := mem_sdiff.mpr ⟨(mem_union.mp inz).resolve_left za,za⟩
        have e : insert z (runA R i) ∩ K = insert z A := by
          rw [← tail i u v.le]; ext; simp; grind
        unfold gain T
        rw [e,tail i u v.le]
        exact (av z hd).le
      rw [dummy _ _ inz]; exact hp)
  rw [preserve] at cost
  have endcost : G (runA R (N+1)) = F (runA Q j)+r*q*((N+1-j:ℕ):ℝ)*mean F (runA Q j) O := by
    rw [cost]; unfold p A; ring
  have goal' : T O = F O := by
    unfold T; rw [inter_eq_left.mpr subset_union_right]; exact goal O sdiff_subset
  refine ⟨G,R,vg,go.trans goal',⟨sz,dis,greedy⟩,endcost.le.trans bound,?_⟩
  rcases strict with rfl|lt
  · exact .inr high
  exact .inl (endcost.trans_lt lt)

end WeaklyModularCurvature.Prefix
