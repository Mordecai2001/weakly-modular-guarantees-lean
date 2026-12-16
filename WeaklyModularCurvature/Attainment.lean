import WeaklyModularCurvature.Assemble
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset Completion Prefix
set_option maxHeartbeats 2000000
variable {q N n d : ℕ} {c h β r U g G : ℝ} {B D : ℕ → ℝ}

def SharpAt (q L : ℕ) (g h c β G r : ℝ) : Prop :=
  ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V),
    Valid F g h c β ∧ O.card = q*L ∧ F O = 1 ∧ Path F Q q L ∧
    F (runA Q L) ≤ geometric L G r c

lemma weaker {V : Type} [DecidableEq V] {F : Finset V → ℝ}
    (v : Valid F G h c β) (le : g ≤ G) : Valid F g h c β :=
  { v with gamma := fun S T dis => (mul_le_mul_of_nonneg_right le
    (sub_nonneg.mpr (v.mono _ _ subset_union_left))).trans (v.gamma S T dis) }

theorem from_tiles (hq : 0 < q) (hd : 0 < d) (dq : d ≤ q) (np : 0 < n)
    (ok : digitsOK d n = true) (tile : Tile d n c h (1-β) r U B D)
    (gp : 0 < G) (gu : G ≤ 4/5) (gg : g ≤ G)
    (hc : 0 ≤ c) (cu : c ≤ 1) (hh : 0 < h) (hu : h ≤ 1)
    (hb : 1/3 ≤ β) (bu : β ≤ 1) (req : r = max h (c+(1-c)/q))
    (base : Base (World q N) q (N+1) G β) (ob : base.O = O q N)
    (pw : n*G/(N+1:ℝ) ≤ n*d/U) (cap : load N G (r-c) ≤ n*d/U) :
    SharpAt q (N+1) g h c β G r := by
  let p := base.p
  have hp : 0 < p := base.hp
  have qp : (0:ℝ) < q := by exact_mod_cast hq
  have pn : (0:ℝ) < n := by exact_mod_cast np
  have ps : q*p = G/((N:ℝ)+1) := by
    have e := base.norm
    push_cast at e
    rw [eq_div_iff (by positivity)]; unfold p; linarith
  let z := 1-q*(r-c)*p
  have ze : z = 1-G*(r-c)/(N+1:ℝ) := by
    unfold z; rw [show q*(r-c)*p = q*p*(r-c) by ring,ps]; ring
  have rp : 0 < r := by rw [req]; exact hh.trans_le (le_max_left _ _)
  obtain ⟨_,v,u,top,_⟩ := slope hq cu hu req
  have hz : 0 ≤ z := by
    rw [ze,sub_nonneg,div_le_iff₀ (by positivity)]
    nlinarith [Nat.cast_nonneg (α := ℝ) N]
  have hz1 : z ≤ 1 := sub_le_self _ (mul_nonneg (mul_nonneg qp.le (sub_nonneg.mpr (v.trans u))) hp.le)
  have up := tile.pos
  have pw' : p ≤ d/(q*U) := by
    rw [mul_div_assoc,← ps] at pw
    rw [le_div_iff₀ (by positivity)]
    apply le_of_mul_le_mul_left _ pn
    linarith [(le_div_iff₀ up).mp pw]
  have cap' : ∑ i : Fin N, p*z^i.val ≤ n*(d/(q*U)) := by
    rw [Fin.sum_univ_eq_sum_range (fun i => p*z^i),← mul_sum]
    rw [load,← ze,← ps] at cap
    rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
    linarith [(le_div_iff₀ up).mp cap]
  have small (S : Finset (Fin N)) (hs : S.card ≤ n) :
      ∃ F, Copy (Q q N) (O q N) G h c β p (d/(q*U)) 0 q r (sel S) F :=
    sample_copy (idx := idx hq) hd dq hc bu
      (fun T => build d n (key n S T) U B) (fun T => build d n (key n S T) U D)
      (fun _ => base.H) (fun T ht => sample_of_tile hq hd ok tile gu base ob S hs T
        (mem_powersetCard.mp ht).2)
  obtain ⟨F,hf,goal,path,cost,meanle⟩ :=
    prefix_witness hq hp.le (by positivity) pw' hz hz1 cap' small
  obtain ⟨Z,zs,zd,zo⟩ := reserve path O_card (by simp [World,Fintype.card_sum]; nlinarith)
  obtain ⟨H,R,vH,oH,pH,t⟩ := Prefix.complete hf path hq O_card hc cu hu (by linarith)
    (by linarith) rp req Z zs zd zo
  refine ⟨World q N,inferInstance,inferInstance,H,R,O q N,weaker vH gg,O_card,oH.trans goal,pH,t.1.trans ?_⟩
  rw [cost]
  apply le_trans (add_le_add_right (mul_le_mul_of_nonneg_left meanle (by positivity :
    0 ≤ r*q)) (q*r*∑ i ∈ range N, p*z^i))
  change q*r*(∑ i ∈ range N, p*z^i)+r*q*(p*z^N) ≤ geometric (N+1) G r c
  rw [geometric,Nat.cast_add,Nat.cast_one,← ze,sum_range_succ,← mul_sum,
    show G*r/((N:ℝ)+1) = q*p*r by rw [ps]; ring]
  exact le_of_eq (by ring)
end WeaklyModularCurvature.Triples
