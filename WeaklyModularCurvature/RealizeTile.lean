import WeaklyModularCurvature.Slots
import WeaklyModularCurvature.Bounds
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset Completion Prefix JT
set_option maxHeartbeats 1800000
variable {q N n d : ℕ} {c h β r U g : ℝ} {B D : ℕ → ℝ}
def sel (S : Finset (Fin N)) := fun i => if i ∈ S then (1:ℝ) else 0
lemma position (S : Finset (Fin N)) (w : ℝ) (i) (hi : i ≤ N) :
    (∑ j ∈ range i, price w 0 (sel S) j) = w * pos S i := by
  induction i with
  | zero => simp [pos]
  | succ i ih =>
    have l : i < N := hi
    rw [sum_range_succ,ih l.le,price,dif_pos l]
    have e := pos_succ S ⟨i,l⟩
    simp only at e
    rw [e]
    by_cases k : (⟨i,l⟩ : Fin N) ∈ S <;> simp [sel,k,mul_add]

lemma sample_of_tile (hq : 0 < q) (hd : 0 < d) (ok : digitsOK d n = true)
    (tile : Tile d n c h (1-β) r U B D) (gu : g ≤ 4/5)
    (base : Base (World q N) q (N+1) g β) (ob : base.O = O q N)
    (S : Finset (Fin N)) (cap : S.card ≤ n) (T : Finset (Fin q)) (size : T.card = d) :
    Sample (Q q N) (O q N) (idx hq) g h c β base.p (d/(q*U)) 0 r (sel S)
      T (build d n (key n S T) U B) (build d n (key n S T) U D) base.H := by
  have outside (A) (a) (ha : a ∉ O q N) : gain base.H A a = 0 := by
    by_cases u : a ∈ A
    · simp [gain,insert_eq_of_mem u]
    rw [base.row_gain A u,cnt_gain _ _ _ u,ob,ite_eq_right ha,mul_zero]
  have p := tile.pos
  have old := run_number ok S T size cap
  have act (i) (j : Fin N) (ij : i ≤ j.val) (a : Fin q) :
      let b := gain (build d n (key n S T) U B) (runA (Q q N) i) (label j a)
      let v := pick N T a j.val (price (d/(q*U)) 0 (sel S) j.val)
      b ≤ v ∧ (i = j.val → b = v) := by
    dsimp only
    unfold build
    rw [gain_number _ _ _ _ _ _ _ (future _ _ ij _),old i (ij.trans j.isLt.le)]
    by_cases l : j ∈ S ∧ a ∈ T
    · have k := pos_lt cap l.1
      have e := (tile.path _ (pos_small S cap i)).2.2 _ k (pos_mono S ij)
      simp only [label,key,l.1,l.2,and_self,ite_true,ite_eq_left k,pick,price,j.isLt,
        dif_pos,sel,mul_one,size]
      have eq : (d:ℝ)/(q*U)*q/d = 1/U := by field_simp
      rw [eq]
      exact ⟨div_le_div_of_nonneg_right e.1 p.le,fun t => by rw [e.2 (by rw [t])]⟩
    by_cases u : a ∈ T
    · have nj : j ∉ S := fun v => l ⟨v,u⟩
      simp [label,key,pick,price,j.isLt,sel,nj]
    simp [label,key,pick,price,j.isLt,sel,u]
  refine ⟨transfer ok (room_key S T size) tile gu _ base.valid (fun A => (base.Hb A).2) ?_,
    ob ▸ base.hO,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · intro A a ha
    apply outside
    intro t
    obtain ⟨a,_,rfl⟩ := mem_image.mp t
    simp [key] at ha
  · have z : number d n (key n S T) (O q N) = 0 := by
      apply sum_eq_zero
      intro a ha
      obtain ⟨a,_,rfl⟩ := mem_image.mp ha
      simp [key]
    simp [build,z,show D 0 = 0 by simpa [stop] using (tile.path 0 (by omega)).2.1]
  · intro i _
    simp [Base.H,ob,cnt_empty _ _ (noO i)]
  · rw [runA_succ,show Q q N N = ∅ by simp [Q],union_empty,sum_range_succ,
      price,dif_neg (lt_irrefl N),add_zero,position S _ N le_rfl]
    unfold build
    rw [old N le_rfl,(tile.path _ (pos_small S cap N)).1]
    field_simp
  · intro i hi
    unfold build
    obtain ⟨l,v,_⟩ := tile.path _ (pos_small S cap i)
    rw [old i hi,l,v,position S _ i hi]
    field_simp
  · intro i hi a ha
    by_cases l : i < N
    · obtain ⟨a,rfl⟩ := (Q_mem l a).mp ha
      exact (act _ ⟨i,l⟩ le_rfl a).2 rfl
    simp [Q,l] at ha
  · intro i j ij hj a ha
    by_cases l : j < N
    · obtain ⟨a,rfl⟩ := (Q_mem l a).mp ha
      exact (act _ ⟨j,l⟩ ij a).1
    simp [Q,l] at ha
  · intro i j ij hj a ha
    by_cases l : j < N
    · obtain ⟨a,rfl⟩ := (Q_mem l a).mp ha
      exact outside _ _ (by simp [label,O])
    simp [Q,l] at ha
  · intro i hi a ha
    have v := disjoint_right.mp (noO i) ha
    rw [base.row_gain _ v,cnt_gain _ _ _ v,ob,cnt_empty _ _ (noO i),ite_eq_left ha]
    unfold build
    rw [gain_number _ _ _ _ _ _ _ v]
    obtain ⟨a,_,rfl⟩ := mem_image.mp ha
    simp [key]
end WeaklyModularCurvature.Triples
