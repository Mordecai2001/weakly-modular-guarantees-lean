import WeaklyModularCurvature.Sample
import WeaklyModularCurvature.Sharp

namespace WeaklyModularCurvature.Triples
open Finset Prefix Completion
noncomputable section
set_option maxHeartbeats 900000

def floorG (k : ℕ) (g β : ℝ) := max g (k*(1-β)/(k-β))
def geometric (L : ℕ) (G r c : ℝ) :=
  (G*r/L)*∑ i ∈ range L, (1-G*(r-c)/L)^i

lemma capG (k : ℕ) (g β : ℝ) (hk : 2 ≤ k) (bg : 1/3 ≤ β) (bu : β ≤ 1) (gu : g ≤ 4/5) :
    floorG k g β ≤ 4/5 := by
  have h : (2:ℝ) ≤ k := by exact_mod_cast hk
  unfold floorG
  exact max_le gu ((div_le_iff₀ (by linarith : 0 < (k:ℝ)-β)).mpr
    (by nlinarith [mul_nonneg (sub_nonneg.mpr h) (sub_nonneg.mpr bg)]))

variable {V : Type} [DecidableEq V] {F : Finset V → ℝ} {Q : ℕ → Finset V}
    {O : Finset V} {g h c r β : ℝ} {q L : ℕ}

lemma effective (hf : Valid F g h c β) (hk : 2 ≤ q*L)
    (hb : 0 ≤ β) (bu : β ≤ 1) (hg : 0 < g) :
    RunSubmodRatio F Q (q*L) L (floorG (q*L) g β) := by
  intro i _ T dis size
  let A := runA Q i
  let k := ((q*L:ℕ):ℝ)
  have kp : (2:ℝ) ≤ k := by unfold k; exact_mod_cast hk
  have ss : (T.card:ℝ) ≤ k := by unfold k; exact_mod_cast size
  have gc := hf.gamma _ _ dis
  have mono : 0 ≤ F (A∪T)-F A := sub_nonneg.mpr (hf.mono _ _ subset_union_left)
  unfold floorG
  rw [max_mul_of_nonneg _ _ mono]
  refine max_le gc ?_
  by_cases b : β = 1
  · simp only [b,sub_self,mul_zero,zero_div,zero_mul]
    exact sum_nonneg (fun a _ => gain_nonneg F hf.mono _ _)
  by_cases emp : T = ∅
  · simp [emp]
  have t : 1 ≤ (T.card:ℝ) := by exact_mod_cast card_pos.mpr (nonempty_iff_ne_empty.mpr emp)
  have hi : k*(1-β)/(k-β)*((T.card:ℝ)-β) ≤ T.card*(1-β) := by
    rw [div_mul_eq_mul_div,div_le_iff₀ (by linarith : 0 < k-β)]
    linarith [mul_nonneg (mul_nonneg hb (sub_nonneg.mpr bu)) (sub_nonneg.mpr ss)]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr ((lt_of_le_of_ne bu b).trans_le t))
  have d := mul_le_mul_of_nonneg_right hi mono
  have e := inverse_floor F β hf.hi A T dis
  change ((T.card:ℝ)-β)*(k*(1-β)/(k-β)*(F (A∪T)-F A)) ≤ ((T.card:ℝ)-β)*∑ z ∈ T, gain F A z
  linarith only [d,e]

lemma geom_phi (r G c : ℝ) (L : ℕ) (hr : 0 < r) :
    phi (1-c/r) (G*r/L) L = geometric L G r c := by
  let a := 1-c/r
  let x := G*r/L
  have step : G*(r-c)/L = a*x := by unfold a x; rw [← mul_div_assoc]; congr 1; field_simp
  rw [geometric,step]
  change phi a x L = x*∑ i ∈ range L, (1-a*x)^i
  unfold phi
  split
  next e => simp [e,mul_comm]
  next ne =>
    apply (div_eq_iff ne).mpr
    linarith [mul_geom_sum (1-a*x) L]

theorem geometric_lower (hf : Valid F g h c β) (path : Path F Q q L)
    (size : O.card = q*L) (hq : 0 < q) (hk : 2 ≤ q*L) (hg : 0 < g) (gu : g ≤ 4/5)
    (hc : 0 ≤ c) (cu : c ≤ 1) (hh : 0 < h) (hu : h ≤ 1)
    (hb : 1/3 ≤ β) (bu : β ≤ 1) (req : r = max h (c+(1-c)/q)) :
    geometric L (floorG (q*L) g β) r c * F O ≤ F (runA Q L) := by
  have gp : 0 < floorG (q*L) g β := hg.trans_le (le_max_left _ _)
  have rp : 0 < r := by rw [req]; exact hh.trans_le (le_max_left _ _)
  obtain ⟨_,u,v,top,_⟩ := slope hq cu hu req
  have a := theorem1_credit_run F Q O q L _ r (1-c) hq gp
    ((capG _ _ _ hk hb bu gu).trans (by norm_num)) top (by linarith) (by linarith)
    hf.zero hf.mono (effective hf hk (by linarith) bu hg) (batch hf path hq cu req)
    (runCurvStart_of _ _ _ _ _ (by rw [sub_sub_cancel]; exact hf.lo))
    path.size path.dis path.greedy size
  rwa [sub_sub_cancel,geom_phi _ _ _ _ rp] at a

/-- One common uniform d-subset of positions can be used across all
selected batches. Its average gives the exact price of every item. -/
theorem attain_samples {N n d : ℕ} (idx : V → Fin q) (p w : ℝ)
    (hd : 0 < d) (dq : d ≤ q) (hc : 0 ≤ c) (hb : β ≤ 1)
    (hp : 0 ≤ p) (hw : 0 < w) (pw : p ≤ w)
    (hz : 0 ≤ 1-q*(r-c)*p) (hz1 : 1-q*(r-c)*p ≤ 1)
    (cap : ∑ i : Fin N, p*(1-q*(r-c)*p)^i.val ≤ n*w)
    (parts : ∀ i ≤ N, ∀ b, b ∉ runA Q i → b ∈ O ∨ ∃ j, i ≤ j ∧ j ≤ N ∧ b ∈ Q j)
    (localData : ∀ S : Finset (Fin N), S.card ≤ n → ∀ T ∈ samples q d,
      ∃ B D H, Sample Q O idx g h c β p w (p*(1-q*(r-c)*p)^N) r
        (fun i => if i ∈ S then 1 else 0) T B D H) :
    ∃ F, Valid F g h c β ∧ F O = 1 ∧
      F (runA Q (N+1)) = q*r*∑ i ∈ range (N+1), p*(1-q*(r-c)*p)^i ∧
      (∀ i ≤ N, ∀ a ∈ Q i, ∀ b, b ∉ runA Q i →
        gain F (runA Q i) b ≤ gain F (runA Q i) a) := by
  classical
  apply attain hp hw pw hz hz1 cap parts
  intro S hs
  choose! B D H good using localData S hs
  exact sample_copy hd dq hc hb B D H good
end
end WeaklyModularCurvature.Triples
