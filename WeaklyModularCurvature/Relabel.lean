import WeaklyModularCurvature.Suffix
import WeaklyModularCurvature.Lift

/-! Restriction, relabeling and symmetrization of the remaining comparator. -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Prefix
open Completion
variable {V W : Type} [DecidableEq V] [DecidableEq W]
variable {g h c β : ℝ} {F : Finset V → ℝ}

theorem restrict (hf : Valid F g h c β) (K : Finset V) :
    Valid (fun A => F (A ∩ K)) g h c β := by
  let H := fun A => F (A ∩ K)
  have e (A : Finset V) (a : V) : gain H A a =
      if a ∈ K then gain F (A ∩ K) a else 0 := by
    by_cases ha : a ∈ K
    · have eq : insert a A ∩ K = insert a (A ∩ K) := by ext; simp; grind
      simp [H,gain,eq,ha]
    · have eq : insert a A ∩ K = A ∩ K := by ext; simp; grind
      simp [H,gain,eq,ha]
  have su (A B : Finset V) : ∑ a ∈ B, gain H A a = ∑ a ∈ B ∩ K, gain F (A ∩ K) a := by
    simp only [e,← sum_filter]
    congr 1
  change Valid H g h c β
  constructor
  · simp [H,hf.zero]
  · exact fun A B d => hf.mono _ _ (inter_subset_inter d (Subset.refl _))
  · intro A B a d ha
    rw [e,e]; split
    · exact hf.lo _ _ _ (inter_subset_inter d (Subset.refl _)) (fun t => ha (mem_inter.mp t).1)
    · simp
  · intro A B a d ha
    rw [e,e]; split
    · exact hf.hi _ _ _ (inter_subset_inter d (Subset.refl _)) (fun t => ha (mem_inter.mp t).1)
    · simp
  · intro A B d
    rw [su]; unfold H; rw [union_inter_distrib_right]
    exact hf.gamma _ _ (d.mono inter_subset_left inter_subset_left)
  · intro A B d
    rw [su]; unfold H; rw [union_inter_distrib_right]
    exact hf.eta _ _ (d.mono inter_subset_left inter_subset_left)

theorem relabel (hf : Valid F g h c β) (e : W ↪ V) :
    Valid (fun A => F (A.map e)) g h c β := by
  let H := fun A : Finset W => F (A.map e)
  have eq (A : Finset W) (a : W) : gain H A a = gain F (A.map e) (e a) := by
    simp [H,gain]
  change Valid H g h c β
  constructor
  · simp [H,hf.zero]
  · exact fun _ _ d => hf.mono _ _ (map_subset_map.mpr d)
  · intro A B a d ha
    rw [eq,eq]
    exact hf.lo _ _ _ (map_subset_map.mpr d) (by simpa)
  · intro A B a d ha
    rw [eq,eq]
    exact hf.hi _ _ _ (map_subset_map.mpr d) (by simpa)
  · intro A B d
    simp only [eq]; unfold H; rw [map_union]; simpa only [sum_map] using hf.gamma (A.map e) (B.map e) (by simpa)
  · intro A B d
    simp only [eq]; unfold H; rw [map_union]; simpa only [sum_map] using hf.eta (A.map e) (B.map e) (by simpa)

theorem weighted {I : Type} (T : Finset I) (f : I → Finset V → ℝ) (w : I → ℝ)
    (hw : ∀ i ∈ T, 0 ≤ w i) (hf : ∀ i ∈ T, Valid (f i) g h c β) :
    Valid (fun A => ∑ i ∈ T, w i*f i A) g h c β := by
  classical
  induction T using Finset.induction_on with
  | empty =>
    constructor <;> intros <;> simp [WeaklyDRSubmodular,WeaklyDRSupermodular,SupermodRatioAll,gain]
  | @insert i T out ih =>
    have a := ih (fun j hj => hw j (mem_insert_of_mem hj)) (fun j hj => hf j (mem_insert_of_mem hj))
    simpa only [sum_insert out,add_comm] using join a (hf i (mem_insert_self _ _)) _ (hw i (mem_insert_self _ _))

variable [Fintype V]

def orbitMean (F : Finset V → ℝ) (D : Finset V) (B : Finset V) : ℝ := by
  classical
  let G := univ.filter fun σ : Equiv.Perm V => ∀ x, x ∉ D → σ x = x
  exact ∑ σ ∈ G, (G.card:ℝ)⁻¹ * F (B.map σ.toEmbedding)

/-- Permuting the unused class preserves the selected labels and turns its
singleton prices at the cut into their mean. -/
theorem average (hf : Valid F g h c β) (A D : Finset V) (dis : Disjoint A D)
    (nd : D.Nonempty) :
    ∃ H, H = orbitMean F D ∧ Valid H g h c β ∧ H (A ∪ D) = F (A ∪ D) ∧
      (∀ B, D ⊆ B → H B = F B) ∧ (∀ B, B ⊆ A → H B = F B) ∧
      (∀ a ∈ D, gain H A a = (∑ z ∈ D, gain F A z)/D.card) ∧
      (∀ B, B ⊆ A → ∀ z, ∃ t, (t = z ∨ z ∈ D ∧ t ∈ D) ∧ gain H B z ≤ gain F B t) ∧
      (∀ B a b, a ∈ D → b ∈ D → a ∉ B → b ∉ B → gain H B a = gain H B b) := by
  classical
  let G := univ.filter fun σ : Equiv.Perm V => ∀ x, x ∉ D → σ x = x
  have ok (σ : Equiv.Perm V) : σ ∈ G ↔ ∀ x, x ∉ D → σ x = x := by simp [G]
  have ne : G.Nonempty := ⟨1,(ok _).mpr (by simp)⟩
  let w : ℝ := (G.card : ℝ)⁻¹
  have pos : (0:ℝ) < G.card := by exact_mod_cast card_pos.mpr ne
  have unit (x : ℝ) : (∑ _σ ∈ G, w*x) = x := by
    rw [sum_const,nsmul_eq_mul]; unfold w; field_simp
  have inside (σ) (hσ : σ ∈ G) (a) (ha : a ∈ D) : σ a ∈ D := by
    by_contra ho
    exact ho ((σ.injective ((ok σ).mp hσ (σ a) ho)).symm ▸ ha)
  have kept (σ) (hσ : σ ∈ G) (B : Finset V) (hb : D ⊆ B ∨ B ⊆ A) :
      B.map σ.toEmbedding = B := by
    apply eq_of_subset_of_card_le _ (by simp)
    intro y hy
    obtain ⟨x,hx,rfl⟩ := mem_map.mp hy
    change σ x ∈ B
    by_cases hd : x ∈ D
    · exact hb.elim (fun t => t (inside σ hσ x hd))
        (fun t => (disjoint_left.mp dis (t hx) hd).elim)
    · rwa [(ok σ).mp hσ x hd]
  let H := fun B : Finset V => ∑ σ ∈ G, w*F (B.map σ.toEmbedding)
  have hold (B) (hb : D ⊆ B ∨ B ⊆ A) : H B = F B :=
    (sum_congr rfl (fun σ hσ => congrArg (fun X => w*F X) (kept σ hσ B hb))).trans (unit _)
  have val : Valid H g h c β :=
    weighted G (fun σ B => F (B.map σ.toEmbedding)) (fun _ => w)
      (fun _ _ => by unfold w; positivity) (fun σ _ => relabel hf σ.toEmbedding)
  have gm (B) (hb : B ⊆ A) (a) :
      gain H B a = ∑ σ ∈ G, w*gain F B (σ a) := by
    unfold gain H
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro σ hσ
    rw [map_insert,kept σ hσ B (.inr hb),mul_sub]; rfl
  refine ⟨H,rfl,val,hold _ (.inl subset_union_right),fun B hB => hold B (.inl hB),
    fun B hB => hold B (.inr hB),?_,?_,?_⟩
  · intro a ha
    have swap (b) (hb : b ∈ D) : gain H A a = gain H A b := by
      rw [gm _ (Subset.refl _) _,gm _ (Subset.refl _) _]
      let τ := Equiv.swap a b
      have close (σ) (hσ : σ ∈ G) : σ * τ ∈ G := by
        apply (ok _).mpr
        intro x hx
        change σ (τ x) = x
        rw [show τ x = x from Equiv.swap_apply_of_ne_of_ne
          (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
        exact (ok σ).mp hσ x hx
      exact sum_bij' (fun σ _ => σ*τ) (fun σ _ => σ*τ) close close
        (by intros; simp [mul_assoc,τ]) (by intros; simp [mul_assoc,τ]) (by intros; simp [τ])
    have perm (σ) (hσ : σ ∈ G) :
        ∑ z ∈ D, gain F A (σ z) = ∑ z ∈ D, gain F A z := by
      simpa only [sum_map,Equiv.toEmbedding_apply] using congrArg (fun X => ∑ z ∈ X, gain F A z) (kept σ hσ D (.inl (Subset.refl _)))
    apply (eq_div_iff (by exact_mod_cast (card_pos.mpr nd).ne' : (D.card : ℝ) ≠ 0)).mpr
    calc
      _ = ∑ _b ∈ D, gain H A a := by rw [sum_const,nsmul_eq_mul,mul_comm]
      _ = ∑ b ∈ D, gain H A b := sum_congr rfl swap
      _ = _ := by
        simp_rw [gm A (Subset.refl _)]
        rw [sum_comm]
        exact (sum_congr rfl (fun σ hσ => by rw [← mul_sum,perm σ hσ])).trans (unit _)
  · intro B hb z
    obtain ⟨σ,hσ,mx⟩ := exists_max_image G (fun σ => gain F B (σ z)) ne
    refine ⟨σ z,?_,?_⟩
    · by_cases hd : z ∈ D
      · exact .inr ⟨hd,inside σ hσ z hd⟩
      exact .inl ((ok σ).mp hσ z hd)
    rw [gm B hb]
    exact (sum_le_sum (fun t ht => mul_le_mul_of_nonneg_left (mx t ht)
      (show 0 ≤ w by unfold w; positivity))).trans_eq (unit _)

  · intro B a b ha hb na nb
    let τ := Equiv.swap a b
    have close (σ) (hσ : σ ∈ G) : σ * τ ∈ G := by
      apply (ok _).mpr
      intro x hx
      change σ (τ x) = x
      rw [show τ x = x from Equiv.swap_apply_of_ne_of_ne
        (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
      exact (ok σ).mp hσ x hx
    unfold gain
    congr 1
    refine sum_bij' (fun σ _ => σ*τ) (fun σ _ => σ*τ) close close
      (by intros; simp [mul_assoc,τ]) (by intros; simp [mul_assoc,τ]) ?_
    intro σ _
    have eq : B.map σ.toEmbedding = B.map (σ*τ).toEmbedding := by
      apply eq_of_subset_of_card_le _ (by simp)
      intro z hz
      obtain ⟨x,hx,rfl⟩ := mem_map.mp hz
      refine mem_map.mpr ⟨x,hx,?_⟩
      change σ (τ x) = σ x
      rw [show τ x = x from Equiv.swap_apply_of_ne_of_ne
        (by rintro rfl; contradiction) (by rintro rfl; contradiction)]
    rw [map_insert,map_insert,eq]; simp [τ]

end WeaklyModularCurvature.Prefix
