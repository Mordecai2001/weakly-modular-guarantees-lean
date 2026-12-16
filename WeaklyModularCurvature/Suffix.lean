import WeaklyModularCurvature.Prefix
import WeaklyModularCurvature.Orbit

/-! # Simultaneous completion after a cut, including a mixed prefix -/
noncomputable section
open Finset
namespace WeaklyModularCurvature.Prefix
open Completion JT
variable {V : Type} [DecidableEq V] {g h c β : ℝ}

lemma add_blocks (F : Finset V → ℝ) (Q : ℕ → Finset V) (S : Finset ℕ)
    (p b : ℝ) (hf : Valid F g h c β) (hp : 0 ≤ p)
    (hb : ∀ i ∈ S, Valid (block (Q i) b) g h c β) :
    Valid (fun A => F A + p*∑ i ∈ S, block (Q i) b A) g h c β := by
  induction S using Finset.induction_on with
  | empty => simpa using hf
  | @insert i S out ih =>
    have a := join (ih (fun j hj => hb j (mem_insert_of_mem hj))) (hb i (mem_insert_self _ _)) p hp
    simp only [sum_insert out,mul_add]
    simpa only [add_assoc,add_comm,add_left_comm] using a

/-- F is the restricted, symmetrized function on the old labels, padded by
dummy labels for the new blocks. The hit hypotheses before j allow different
gains for different selected items, even within a single batch. -/
theorem suffix (F : Finset V → ℝ) (Q : ℕ → Finset V) (O : Finset V)
    (q j L : ℕ) (p b r : ℝ) (_hj : j ≤ L) (hf : Valid F g h c β)
    (hp : 0 ≤ p) (hc : 0 ≤ c) (hcb : c ≤ b) (hbr : b ≤ r) (hr : r ≤ 1)
    (hh : h ≤ r) (hg : g ≤ 1) (hβ : 0 ≤ β) (hq : 0 < q)
    (full : b*q+(1-b) = r*q)
    (size : ∀ i ∈ Ico j L, (Q i).card = q)
    (fresh : ∀ i ∈ Ico j L, Disjoint O (Q i))
    (future : ∀ i k, i ≤ k → k < L → Disjoint (runA Q i) (Q k))
    (past : ∀ i k, k < i → i ≤ L → Q k ⊆ runA Q i)
    (flat : F (runA Q L) = F (runA Q j))
    (zero : ∀ i < L, ∀ k ∈ Ico j L, ∀ a ∈ Q k, gain F (runA Q i) a = 0)
    (high : ∀ i < j, ∀ a ∈ Q i, p ≤ gain F (runA Q i) a)
    (old : ∀ i < j, ∀ a ∈ Q i, ∀ z, z ∉ runA Q i → z ∉ Q i →
      gain F (runA Q i) z ≤ gain F (runA Q i) a)
    (tail : ∀ i ∈ Ico j L, ∀ z, z ∉ runA Q i → gain F (runA Q i) z ≤ p) :
    ∃ G, Valid G g h c β ∧ G O = F O ∧
      (∀ i ≤ j, G (runA Q i) = F (runA Q i)) ∧
      G (runA Q L) = F (runA Q j) + p*((L-j:ℕ):ℝ)*(r*q) ∧
      ∀ i < L, ∀ a ∈ Q i, ∀ z, z ∉ runA Q i → z ∉ Q i →
        gain G (runA Q i) z ≤ gain G (runA Q i) a := by
  let S := Ico j L
  let G := fun A => F A + p*∑ i ∈ S, block (Q i) b A
  have valid : Valid G g h c β := by
    apply add_blocks _ _ _ _ _ hf hp
    intro i hi
    have u := last_block (Q i) b hc hcb hbr hr hg hβ (by rw [size i hi]; exact full)
    refine ⟨u.zero,u.mono,u.lo,u.hi,u.gamma,?_⟩
    intro A B d
    apply le_trans _ (u.eta A B d)
    exact mul_le_mul_of_nonneg_right hh
      (sum_nonneg (fun a _ => sub_nonneg.mpr (u.mono A (insert a A) (subset_insert _ _))))
  have away (A : Finset V) (d : ∀ i ∈ S, Disjoint A (Q i)) : G A = F A := by
    have e : ∀ i ∈ S, block (Q i) b A = 0 := by
      intro i hi; simp [block,shape,cnt_empty _ _ (d i hi)]
    simp [G,sum_eq_zero e]
  have gm (i : ℕ) (il : i < L) (z : V) (hz : z ∉ runA Q i) :
      gain G (runA Q i) z = if ∃ k ∈ S, z ∈ Q k then p else gain F (runA Q i) z := by
    have e : gain G (runA Q i) z = gain F (runA Q i) z +
        p*∑ k ∈ S, gain (block (Q k) b) (runA Q i) z := by
      simp only [gain,G,sum_sub_distrib]; ring
    rw [e]
    split
    next ex =>
      obtain ⟨k,hk,zk⟩ := ex
      have ik : i ≤ k := le_of_not_gt (fun h => hz (past i k h il.le zk))
      rw [sum_eq_single_of_mem k hk,zero i il k hk z zk,block_gain _ _ _ _ hz,
        cnt_gain _ _ _ hz,cnt_empty _ _ (future i k ik (mem_Ico.mp hk).2)]
      · simp [zk,step]
      · intro m hm ne
        have notin : z ∉ Q m := by
          intro zm
          rcases ne.lt_or_gt with lt|gt
          · have kl := (mem_Ico.mp hk).2
            exact disjoint_left.mp (future k k le_rfl kl) (past k m lt kl.le zm) zk
          · have ml := (mem_Ico.mp hm).2
            exact disjoint_left.mp (future m m le_rfl ml) (past m k gt ml.le zk) zm
        rw [block_gain _ _ _ _ hz,cnt_gain _ _ _ hz]; simp [notin]
    next no =>
      have u : ∀ m ∈ S, gain (block (Q m) b) (runA Q i) z = 0 := by
        intro m hm
        have n : z ∉ Q m := fun zm => no ⟨m,hm,zm⟩
        rw [block_gain _ _ _ _ hz,cnt_gain _ _ _ hz]; simp [n]
      simp [sum_eq_zero u]
  refine ⟨G,valid,away O fresh,?_,?_,?_⟩
  · intro i hi
    exact away _ (fun k hk => future i k (hi.trans (mem_Ico.mp hk).1) (mem_Ico.mp hk).2)
  · have e : ∀ i ∈ S, block (Q i) b (runA Q L) = r*q := by
      intro i hi
      have ne : (q:ℝ) ≠ 0 := by positivity
      rw [block,cnt_full _ _ (past L i (mem_Ico.mp hi).2 le_rfl),size i hi,shape,ite_eq_right ne,full]
    unfold G
    rw [flat,sum_congr rfl e,sum_const,nsmul_eq_mul,show S.card = L-j by simp [S]]
    ring
  · intro i il a ha z hz zo
    have na : a ∉ runA Q i := disjoint_right.mp (future i i le_rfl il) ha
    rw [gm i il z hz,gm i il a na]
    by_cases ij : i < j
    · have n : ¬ ∃ k ∈ S, a ∈ Q k := by
        rintro ⟨k,hk,ak⟩
        have kl := (mem_Ico.mp hk).2
        exact disjoint_left.mp (future k k le_rfl kl)
          (past k i (ij.trans_le (mem_Ico.mp hk).1) kl.le ha) ak
      rw [ite_eq_right n]; split
      · exact high i ij a ha
      exact old i ij a ha z hz zo
    · have mem : i ∈ S := mem_Ico.mpr ⟨not_lt.mp ij,il⟩
      rw [ite_eq_left (show ∃ k ∈ S, a ∈ Q k from ⟨i,mem,ha⟩)]
      split
      · exact le_rfl
      exact tail i mem z hz

end WeaklyModularCurvature.Prefix
