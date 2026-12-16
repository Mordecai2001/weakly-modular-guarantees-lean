import WeaklyModularCurvature.Tile
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset
set_option maxHeartbeats 2000000
variable {d n : ℕ} {c h β r U k T T₀ h₀ : ℝ} {B D : ℕ → ℝ}

lemma lower_k (tile : Tile d n c h k r U B D) (hc : 0 ≤ c) (bk : 1-β ≤ k) :
    Tile d n c h (1-β) r U B D := by
  have weaken {a b : ℝ} (p : cmp c k a b) : cmp c (1-β) a b :=
    ⟨p.1,p.2.1,(mul_le_mul_of_nonneg_right bk ((mul_nonneg hc p.1).trans p.2.1)).trans p.2.2⟩
  refine ⟨tile.pos,tile.path,?_⟩
  intro x hx y hy l
  have row := tile.rows x hx y hy l
  refine { row with compare := ?_ }
  intro i hi u
  obtain ⟨a,b,t⟩ := row.compare i hi u
  exact ⟨weaken a,weaken b,weaken t⟩

def SeedOne (n : ℕ) (h k T : ℝ) : Prop :=
  ∃ B D, Tile 1 n (2/5) h k 1 (n/T) B D ∧
    ∀ x < 2*radix 1 n, 0 ≤ B x ∧ B x ≤ n ∧ D x = 2/5*B x

lemma rescale (orig : SeedOne n h₀ k T₀)
    (np : 0 < n) (st : T₀ ≤ T) (tp : 0 < T₀) (tu : T ≤ 1) (cap : (1-c)*T ≤ (3/5)*T₀)
    (cl : 2/5 ≤ c) (cu : c ≤ 1) (hh : h ≤ h₀) (hu : h₀ ≤ 1) (kp : 0 ≤ k) :
    ∃ B D, Tile 1 n c h k 1 (n/T) B D := by
  obtain ⟨B,D,tile,lim⟩ := orig
  have nc : (0:ℝ) < n := by exact_mod_cast np
  have nt := tp.trans_le st
  have cp : 0 ≤ c := by linarith
  have nn : (n:ℝ) ≤ n/T := (le_div_iff₀ nt).mpr (mul_le_of_le_one_right nc.le tu)
  refine ⟨B,fun x => c*B x,div_pos nc nt,?_,?_⟩
  · intro t lt
    obtain ⟨a,_,b⟩ := tile.path t lt
    exact ⟨a,by rw [a]; ring,b⟩
  intro x hx y hy sub
  have row := tile.rows x hx y hy sub
  obtain ⟨x0,xn,ex⟩ := lim x (by omega)
  obtain ⟨_,yn,ey⟩ := lim y (by omega)
  have o := row.order
  rw [ex,ey] at o
  have xy : B x ≤ B y := by linarith
  have u := row.b.1
  have v := row.b.2
  have mp : 0 ≤ mass 1 n x y B := by linarith
  have wh := (mul_le_mul_of_nonneg_right hh mp).trans v
  refine ⟨by nlinarith,by nlinarith [mul_le_mul_of_nonneg_left (xn.trans nn) (sub_nonneg.mpr cu)],
    ⟨u,wh⟩,?_,?_,?_⟩
  · have e : mass 1 n x y (fun j => c*B j) = c*mass 1 n x y B := by
      unfold mass
      rw [mul_sum]; apply sum_congr rfl; intros; ring
    rw [e]; constructor
    · linarith [mul_le_mul_of_nonneg_left u cp]
    linarith [mul_le_mul_of_nonneg_left wh cp]
  · have a := row.mix
    rw [ex,ey] at a
    have old : 0 ≤ (1-h₀)*n + T₀*(B y-B x-h₀*mass 1 n x y B) -
        (3/5)*T₀*(B y-h₀*B x) := by
      have w := mul_le_mul_of_nonneg_left a tp.le
      field_simp at w
      linarith
    have e := one_scale T T₀ (1-c) (B y-B x-h₀*mass 1 n x y B) (B y-h₀*B x)
      ((1-h₀)*n) st cap (by linarith) (by nlinarith) old
    apply le_trans (mul_le_mul_of_nonneg_right hh (show 0 ≤ mass 1 n x y B + n/T - (B x-c*B x)
      by nlinarith))
    field_simp
    linarith
  intro i hi free
  have step (a : ℕ) (ha : a < radix 1 n) : D (a+stride 1 n i) = 2/5*B (a+stride 1 n i) := by
    apply (lim _ _).2.2
    have s : stride 1 n i ≤ radix 1 n := Nat.pow_le_pow_right (by decide : 0 < 1+1) (by omega : n-1-i ≤ n)
    omega
  obtain ⟨a,_,b⟩ := row.compare i hi free
  have j := b.2.1
  unfold marginal at j
  rw [step y hy,ey] at j
  have l : marginal 1 n x i B ≤ marginal 1 n y i B := by unfold marginal; linarith
  have bx := a.1
  have by' := bx.trans l
  have ka := a.2.2
  have cc := (mul_le_of_le_one_left bx cu).trans l
  have g (z) : marginal 1 n z i (fun j => c*B j) = c*marginal 1 n z i B := by
    unfold marginal; ring
  rw [g,g]
  exact ⟨⟨bx,cc,ka⟩,⟨mul_nonneg cp bx,mul_le_mul_of_nonneg_left cc cp,
    by linarith [mul_le_mul_of_nonneg_left ka cp]⟩,
    ⟨bx,mul_le_mul_of_nonneg_left l cp,(mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left by' cu) kp).trans ka⟩⟩
end WeaklyModularCurvature.Triples
