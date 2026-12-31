import V8Math.ScreenRoundOneCut
import V8Math.ScreenSingleCut

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 440000

namespace V8.RealModel.ScreenGrid
noncomputable section

theorem pairRankRisk_gridCuts {n : ℕ} (r : Fin (n+1)) {ρ endPoint cap : ℝ}
    (hρ : 0 ≤ ρ) (hsmall : ρ*(1+4/((r.val+1:ℕ):ℝ)) ≤ 1/100)
    (hEnd : endPoint ∈ Ico (0:ℝ) 1)
    {ι : Type*} (a b low high : ι → ℝ)
    (hA : ∀ i, a i ∈ Icc (0:ℝ) 1) (hB : ∀ i, b i ∈ Icc (0:ℝ) 1)
    (hab : ∀ i, a i < b i)
    (hCover : ∀ t ∈ Icc (0:ℝ) endPoint, ∃ i, t ∈ Icc (a i) (b i))
    (hCap : ∀ i, (high i-low i)*((n+2:ℝ)*(b i-a i))^2 ≤ cap)
    {f g l h : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g) (hl : Antitone l) (hh : Antitone h)
    (hf₀ : ∀ x, f x ∈ Icc (0:ℝ) 8) (hg₀ : ∀ x, g x ∈ Icc (0:ℝ) 8)
    (hl₀ : ∀ x, l x ∈ Icc (0:ℝ) 8) (hh₀ : ∀ x, h x ∈ Icc (0:ℝ) 8)
    (hlf : ∀ x, l x ≤ f x) (hlg : ∀ x, l x ≤ g x)
    (hfh : ∀ x, f x ≤ h x) (hgh : ∀ x, g x ≤ h x)
    (hfSame : ∀ x, endPoint < x → l x = f x) (hgSame : ∀ x, endPoint < x → l x = g x)
    (hL : ∀ i, ∀ x ∈ Ico (a i) (b i), l x = low i)
    (hH : ∀ i, ∀ x ∈ Ico (a i) (b i), h x = high i) :
    ∃ i j : ι, ∃ s t : ℝ, (s = a i ∨ s = b i) ∧ (t = a j ∨ t = b j) ∧
      pairRankRisk (n+2) (r.val+1) ρ f g ≤
        pairRankRisk (n+2) (r.val+1) ρ (cutProfile s l h) (cutProfile t l h)+
          (101/100)*cap/((r.val+1:ℕ):ℝ) := by
  let N := n+2
  let k := r.val+1
  let F s := cutProfile s l h
  have hk : 0 < k := by dsimp [k]; omega
  have hkn : k ≤ N := by dsimp [k,N]; omega
  have hLH (x : ℝ) : l x ≤ h x := (hlf x).trans (hfh x)
  have af (s : ℝ) : Antitone (F s) := fun _ _ hxy =>
    cutProfile_antitoneOn (hl.antitoneOn univ) (hh.antitoneOn univ) (fun x (_ : x ∈ univ) => hLH x)
      s (mem_univ _) (mem_univ _) hxy
  have bf (s x : ℝ) : F s x ∈ Icc (0:ℝ) 8 := by
    unfold F cutProfile
    split_ifs
    · exact hh₀ x
    · exact hl₀ x
  have hGap (i : ι) : high i-low i ∈ Icc (0:ℝ) 8 := by
    have ha : a i ∈ Ico (a i) (b i) := ⟨le_rfl,hab i⟩
    rw [← hL i _ ha,← hH i _ ha]
    exact ⟨sub_nonneg.mpr (hLH _),sub_le_self _ (hl₀ _).1 |>.trans (hh₀ _).2⟩
  obtain ⟨x,hx,hxRisk⟩ := singleCut_pairRankRisk r hρ hEnd hf hg.measurable hl hh
    hf₀ hg₀ hl₀ hh₀ hlf hfh hfSame
  obtain ⟨y,hy,hyRisk⟩ := singleCut_pairRankRisk r hρ hEnd hg (af x).measurable hl hh
    hg₀ (bf x) hl₀ hh₀ hlg hgh hgSame
  have hxy : pairRankRisk N k ρ f g ≤ pairRankRisk N k ρ (F x) (F y) := by
    change pairRankRisk N k ρ g (F x) ≤ pairRankRisk N k ρ (F y) (F x) at hyRisk
    rw [pairRankRisk_comm N k ρ g (F x),pairRankRisk_comm N k ρ (F y) (F x)] at hyRisk
    exact hxRisk.trans hyRisk
  obtain ⟨i,hi⟩ := hCover x hx
  obtain ⟨j,hj⟩ := hCover y hy
  obtain ⟨s,hs,hRs⟩ := oneCut_round_pairRankRisk (n := n+1) hk hkn hρ
    (hA i) (hB i) (hab i) hi hl hh (af y).measurable hl₀ hh₀ (bf y) hLH (hL i) (hH i)
  obtain ⟨t,ht,hRt⟩ := oneCut_round_pairRankRisk (n := n+1) hk hkn hρ
    (hA j) (hB j) (hab j) hj hl hh (af s).measurable hl₀ hh₀ (bf s) hLH (hL j) (hH j)
  let m (i : ι) := (n+2:ℝ)*(b i-a i)
  let E (i : ι) := oneCutRoundingCost ρ k (high i-low i) (m i)
  have hsRisk : pairRankRisk N k ρ (F x) (F y) ≤ pairRankRisk N k ρ (F s) (F y)+E i := by
    simpa only [N,m,E,F,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] using hRs
  have htRisk : pairRankRisk N k ρ (F s) (F y) ≤ pairRankRisk N k ρ (F s) (F t)+E j := by
    rw [pairRankRisk_comm N k ρ (F s) (F y),pairRankRisk_comm N k ρ (F s) (F t)]
    simpa only [N,m,E,F,Nat.cast_add,Nat.cast_one,show (n:ℝ)+1+1 = (n:ℝ)+2 by ring] using hRt
  refine ⟨i,j,s,t,hs,ht,hxy.trans ?_⟩
  exact twoRoundedCuts_risk_bound hρ (by exact_mod_cast hk) (hGap i) (hGap j) (hCap i) (hCap j)
    hsmall hsRisk htRisk

end
end V8.RealModel.ScreenGrid
