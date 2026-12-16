import WeaklyModularCurvature.Geometric
import WeaklyModularCurvature.Choose
import WeaklyModularCurvature.Endpoint

/-! Attainment on the uniform region, including the additional singleton cases. -/
noncomputable section
namespace WeaklyModularCurvature.Triples
open Finset Completion Prefix
set_option maxHeartbeats 1800000
variable {q N : ℕ} {c h β g G r : ℝ}

theorem uniform_witness (hq : 0 < q) (hk : 2 ≤ q*(N+1))
    (gp : 0 < g) (gu : g ≤ 4/5) (cl : 2/5 ≤ c) (cu : c ≤ 1)
    (hp : 0 < h) (hu : h ≤ 29/35) (hb : 1/3 ≤ β) (bu : β ≤ 1)
    (extra : q = 1 → 7/20 ≤ β ∨ h ≤ 413/500)
    (eq : G = floorG (q*(N+1)) g β) (req : r = max h (c+(1-c)/q)) :
    SharpAt q (N+1) g h c β G r := by
  have gg : g ≤ G := by rw [eq]; exact le_max_left _ _
  have pos := gp.trans_le gg
  have top : G ≤ 4/5 := by rw [eq]; exact capG _ _ _ hk hb bu gu
  have fl : (q*(N+1):ℕ)*(1-β) ≤ G*((q*(N+1):ℕ)-β) := by
    have k : (2:ℝ) ≤ (q*(N+1):ℕ) := by exact_mod_cast hk
    apply (div_le_iff₀ (by linarith)).mp
    rw [eq]; exact le_max_right _ _
  have suff (d) (hd : d = 1 ∨ d = 2) (dq : d ≤ q) (f : Funded N d G c h β r) :
      SharpAt q (N+1) g h c β G r := by
    obtain ⟨U,B,D,t,pw,cap⟩ := f
    let base := Base.make (O q N) O_card hq (Nat.succ_pos _) hk pos
      (by linarith) (by linarith) fl
    exact from_tiles hq (by omega) dq (by have := ns N; omega) (digits hd (ns N)) t
      pos top gg (by linarith) cu hp (by linarith) hb bu req base rfl pw cap
  by_cases a : q = 1
  · have hn : 1 ≤ N := by rw [a,one_mul] at hk; omega
    have b : r = 1 := by rw [req,a]; simp; exact (show h ≤ 1 by linarith)
    apply suff 1 (.inl rfl) hq
    rw [b]
    exact fund_one hn pos.le top cl cu hu hb (extra a)
  have q2 : 2 ≤ q := by omega
  have use_clip := geo_clip (N := N) q2 pos top gg cl cu hp hu hb bu req fl
  by_cases n : N = 0
  · apply use_clip
    obtain ⟨_,_,_,u,_⟩ := slope hq cu (by linarith) req
    simpa [n] using u
  rcases region_cases N q G c h r q2 pos.le top cl cu hu req with cond|⟨rh,reg,l,u⟩
  · exact use_clip cond
  apply suff 2 (.inr rfl) q2
  rw [rh] at l u ⊢
  exact fund_two (by omega) pos.le top hb reg l u

/-- The lower bound is attained on a finite labeled instance. The designated
comparator is optimal over all sets of at most the budget. -/
theorem uniform_minimum (hq : 0 < q) (hk : 2 ≤ q*(N+1))
    (gp : 0 < g) (gu : g ≤ 4/5) (cl : 2/5 ≤ c) (cu : c ≤ 1)
    (hp : 0 < h) (hu : h ≤ 29/35) (hb : 1/3 ≤ β) (bu : β ≤ 1)
    (extra : q = 1 → 7/20 ≤ β ∨ h ≤ 413/500)
    (eq : G = floorG (q*(N+1)) g β) (req : r = max h (c+(1-c)/q)) :
    ∃ (V : Type) (_ : Fintype V) (_ : DecidableEq V) (F : Finset V → ℝ)
      (Q : ℕ → Finset V) (O : Finset V),
      Valid F g h c β ∧ O.card = q*(N+1) ∧ F O = 1 ∧ Path F Q q (N+1) ∧
      F (runA Q (N+1)) = geometric (N+1) G r c ∧
      ∀ S : Finset V, S.card ≤ q*(N+1) → F S ≤ F O := by
  obtain ⟨V,fin,dec,F,Q,O,v,size,goal,path,cost⟩ :=
    uniform_witness hq hk gp gu cl cu hp hu hb bu extra eq req
  have bound (T : Finset V) (s : T.card = q*(N+1)) :
      geometric (N+1) G r c * F T ≤ F (runA Q (N+1)) := by
    rw [eq]
    exact geometric_lower v path s hq hk gp gu (by linarith) cu hp (by linarith) hb bu req
  have exact_cost : F (runA Q (N+1)) = geometric (N+1) G r c :=
    le_antisymm cost (by simpa [goal] using bound O size)
  obtain ⟨_,_,_,up,hr,_⟩ := slope hq cu (by linarith) req
  have pos := geo_pos N (show 0 < G by rw [eq]; exact gp.trans_le (le_max_left _ _))
    (show G ≤ 4/5 by rw [eq]; exact capG _ _ _ hk hb bu gu) (hp.trans_le hr) up (by linarith : 0 ≤ c)
  exact ⟨V,fin,dec,F,Q,O,v,size,goal,path,exact_cost,
    completion_optimal F _ _ _ _ pos goal exact_cost bound v.mono size⟩
end WeaklyModularCurvature.Triples
