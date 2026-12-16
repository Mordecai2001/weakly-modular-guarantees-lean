import WeaklyModularCurvature.UseBox
import WeaklyModularCurvature.UseLower
import WeaklyModularCurvature.UseMiddle
import WeaklyModularCurvature.UseOne
noncomputable section
namespace WeaklyModularCurvature.Triples
set_option maxHeartbeats 1200000
variable {N : ℕ} {c h β G : ℝ}

lemma select_two (reg : rectangles c h) (hb : 1/3 ≤ β) :
    ∃ B D, Tile 2 (slots N) c h (1-β) h ((slots N:ℝ)*2*factor N (h-c)) B D := by
  have hc : 0 ≤ c := by rcases reg with a|a|a <;> linarith [a.1]
  suffices ∃ B D, Tile 2 (slots N) c h (2/3) h ((slots N:ℝ)*2*factor N (h-c)) B D by
    obtain ⟨b,d,t⟩ := this
    exact ⟨b,d,lower_k t hc (by linarith)⟩
  unfold slots factor
  split_ifs <;> norm_num
  · rcases reg with ⟨a,b,e,f⟩|⟨a,b,e,f⟩|⟨a,b,e,f⟩
    · convert usetileLower1 c h a b e f using 3 <;> ring
    · convert usetileMiddle1 c h a b e f using 3 <;> ring
    · convert usetileBox1 c h a b e f using 3 <;> ring
  · rcases reg with ⟨a,b,e,f⟩|⟨a,b,e,f⟩|⟨a,b,e,f⟩
    · convert usetileLower2 c h a b e f using 3 <;> ring
    · convert usetileMiddle2 c h a b e f using 3 <;> ring
    · convert usetileBox2 c h a b e f using 3 <;> ring
  · rcases reg with ⟨a,b,e,f⟩|⟨a,b,e,f⟩|⟨a,b,e,f⟩
    · convert usetileLower3 c h a b e f using 3 <;> ring
    · convert usetileMiddle3 c h a b e f using 3 <;> ring
    · convert usetileBox3 c h a b e f using 3 <;> ring

lemma select_one (hu : h ≤ 29/35)
    (hb : 1/3 ≤ β) (extra : 7/20 ≤ β ∨ h ≤ 413/500) :
    ∃ k h₀, SeedOne (slots N) h₀ k (singleT N β) ∧ 0 ≤ k ∧ 1-β ≤ k ∧ h ≤ h₀ ∧ h₀ ≤ 1 ∧
      0 < singleT N β := by
  unfold slots singleT
  split
  · exact ⟨_,_,usetileOne1,by norm_num,by linarith,hu,by norm_num,by norm_num⟩
  split
  · exact ⟨_,_,usetileOne2,by norm_num,by linarith,hu,by norm_num,by norm_num⟩
  split
  next high => exact ⟨_,_,usetileOne3B,by norm_num,by linarith,hu,by norm_num,by norm_num⟩
  next low => exact ⟨_,_,usetileOne3,by norm_num,by linarith,extra.resolve_left low,by norm_num,by norm_num⟩

def Funded (N d : ℕ) (G c h β r : ℝ) : Prop :=
  ∃ U B D, Tile d (slots N) c h (1-β) r U B D ∧
    (slots N:ℝ)*G/(N+1:ℝ) ≤ (slots N:ℝ)*d/U ∧ load N G (r-c) ≤ (slots N:ℝ)*d/U

lemma ns (N : ℕ) : slots N = 1 ∨ slots N = 2 ∨ slots N = 3 := by
  unfold slots; split_ifs <;> simp

lemma fund_two (hn : 1 ≤ N) (gp : 0 ≤ G) (gu : G ≤ 4/5) (hb : 1/3 ≤ β)
    (reg : rectangles c h) (l : 0 < h-c) (u : h-c ≤ 3/7) :
    Funded N 2 G c h β h := by
  obtain ⟨B,D,t⟩ := select_two (N := N) reg hb
  have np : 0 < slots N := by have := ns N; omega
  refine ⟨_,_,_,t,?_⟩
  rw [show (slots N:ℝ)*(2:ℕ)/((slots N:ℝ)*2*factor N (h-c)) = 1/factor N (h-c) by
    push_cast; rw [div_mul_eq_div_div,div_self (by positivity)]]
  exact two_capacity N G (h-c) hn gp gu l u

lemma fund_one (hn : 1 ≤ N) (gp : 0 ≤ G) (gu : G ≤ 4/5)
    (cl : 2/5 ≤ c) (cu : c ≤ 1) (hu : h ≤ 29/35)
    (hb : 1/3 ≤ β) (extra : 7/20 ≤ β ∨ h ≤ 413/500) :
    Funded N 1 G c h β 1 := by
  obtain ⟨k,h₀,a,kp,bk,hh,top,s⟩ := select_one (N := N) hu hb extra
  obtain ⟨T,pw,cap,st,tu,bound⟩ := one_capacity N G (1-c) β hn gp gu (by linarith) (by linarith)
  have np : 0 < slots N := by have := ns N; omega
  obtain ⟨B,D,t⟩ := rescale a np st s tu bound cl cu hh top kp
  refine ⟨_,_,_,lower_k t (by linarith) bk,?_⟩
  have tp := s.trans_le st
  rw [show (slots N:ℝ)*(1:ℕ)/((slots N:ℝ)/T) = T by push_cast; field_simp]
  exact ⟨pw,cap⟩
end WeaklyModularCurvature.Triples
