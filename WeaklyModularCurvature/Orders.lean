import WeaklyModularCurvature.Extract
noncomputable section
namespace WeaklyModularCurvature.Interaction
open Finset Completion Prefix
set_option maxHeartbeats 2000000

variable {V : Type} [DecidableEq V] [Fintype V] {m : ℕ} {O : Finset V}
    {Q : ℕ → Finset V} {F : Finset V → ℝ}

/-- Extract a symmetric count table from any labeled disjoint prefix,
preserving its final mean, its comparator and its decisions. -/
theorem extract (hv : Valid F (4/5) (17/20) (1/20) (1/2))
    (path : Path F Q 1 (m+1)) (dis : Disjoint (runA Q m) O)
    (size : O.card = m+1) (norm : F O = 1) (ok : grid m = true) (lay : layout m = true) :
    ∃ H D, H = orbitMean F O ∧ Valid H (4/5) (17/20) (1/20) (1/2) ∧ Fibers m (bins O Q) D ∧
      flat m (bins O Q) H ∧ feasible m (fun t => H (point m D t)) ∧
      H (point m D (2^(m+1)-1)) ≤ F (runA Q (m+1)) := by
  classical
  obtain ⟨D,p⟩ := mk_fibers path dis size ok lay
  obtain ⟨H,formula,hv',_,hold,fixed,av,dom,symm⟩ :=
    average hv (runA Q m) O dis (card_pos.mp (by omega))
  have same : flat m (bins O Q) H := by
    intro i hi A a b ha hb na nb
    cases i with
    | zero => exact symm A _ _ ha hb na nb
    | succ i =>
      obtain ⟨t,eq⟩ := card_eq_one.mp (path.size i (by omega))
      simp [bins,eq] at ha hb
      rw [ha,hb]
  let f := fun i => H (point m D i)
  have z : f 0 = 0 := by unfold f; rw [empty_point p,hv'.zero]
  have correct : ∀ r ∈ choices m, 0 ≤ evalRow f r := by
    intro r hr
    obtain ⟨i,hi,w⟩ := List.mem_flatMap.mp hr
    obtain ⟨j,jm,rfl⟩ := List.mem_map.mp w
    have im := List.mem_range.mp hi
    have jm' : j ≤ m ∧ (j=0 ∨ i+1 < j) := by simpa [axes,Nat.lt_succ_iff] using jm
    obtain ⟨x,hx⟩ := prefix_point p i im.le
    obtain ⟨a,ha⟩ := card_pos.mp (show 0 < (Q i).card by rw [path.size i (by omega)]; decide)
    have na := disjoint_left.mp (path.dis i (by omega)) ha
    have jcard : 0 < (bins O Q j).card := by rw [p.size j jm'.1]; unfold capacity; split <;> omega
    obtain ⟨b,hb⟩ := card_pos.mp jcard
    have old : b ∉ runA Q (i+1) := by
      rcases jm'.2 with rfl|k
      · exact fun u => disjoint_left.mp dis (grows Q im u) hb
      have t : b ∈ Q (j-1) := by simpa [bins,show j ≠ 0 by omega] using hb
      exact fun u => disjoint_left.mp (path.dis (j-1) (by omega)) t
        (grows Q (show i+1 ≤ j-1 by omega) u)
    have nb : b ∉ runA Q i := fun u => old (grows Q (Nat.le_succ _) u)
    have u := p.unit_gain same x im a (by simpa [bins] using ha) (by rwa [hx])
    have v := p.unit_gain same x jm'.1 b hb (by rwa [hx])
    rw [hx] at u v
    have he : gain H (runA Q i) a = gain F (runA Q i) a := by
      unfold gain
      rw [fixed _ (insert_subset (past_mem Q i m im ha) (grows Q im.le)),fixed _ (grows Q im.le)]
    obtain ⟨t,choice,le⟩ := dom _ (grows Q im.le) b
    have late : t ∉ runA Q (i+1) := by
      rcases choice with rfl|⟨_,ht⟩
      · exact old
      exact fun w => disjoint_left.mp dis (grows Q im w) ht
    have l := path.greedy i (by omega) a ha t
      (fun w => late (mem_union.mpr (.inl w))) (fun w => late (mem_union.mpr (.inr w)))
    change 0 ≤ evalRow f [(before m i+step m (i+1),1),(before m i+step m j,-1)]
    norm_num [evalRow,f]
    linarith only [l,le,he,u,v]
  refine ⟨H,D,formula,hv',p,same,⟨z,by dsimp only; rw [goal_point p,hold _ (Subset.refl _),norm],?_⟩,?_⟩
  · intro x y r hr
    unfold blockRows at hr
    split at hr
    next h => exact p.pair_sound same hv' h.1 h.2 z _ hr
    split at hr
    · exact correct _ hr
    simp at hr
  obtain ⟨x,hx⟩ := prefix_point p m le_rfl
  obtain ⟨a,ha⟩ := card_pos.mp (show 0 < O.card by omega)
  have u := p.unit_gain same x (Nat.zero_le _) a ha (by rw [hx]; exact disjoint_right.mp dis ha)
  have e : before m m+step m 0 = 2^(m+1)-1 := by
    rw [before,step,Nat.sub_self,pow_zero,Nat.sub_zero,pow_succ]
    have : 0 < (2:ℕ)^m := by positivity
    omega
  rw [hx,e,av a ha,fixed _ (Subset.refl _)] at u
  have pay : RunSupermodRatio F Q (m+1) 1 := batch hv path (by decide) (by norm_num) (by norm_num)
  have l := project (O := O) path pay (by decide) (by norm_num) (by simp [size])
  rw [mean,sdiff_eq_self_of_disjoint dis.symm] at l
  push_cast at l; linarith

end WeaklyModularCurvature.Interaction
