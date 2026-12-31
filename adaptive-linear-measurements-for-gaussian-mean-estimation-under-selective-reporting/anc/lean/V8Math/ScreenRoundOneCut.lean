import V8Math.ScreenCutCellAverage
import V8Math.ScreenPairRankRisk

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 580000

namespace V8.RealModel.ScreenGrid
noncomputable section

open Ranks

private theorem integral_sq_sub_const {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F : Ω → ℝ} (hF : MemLp F 2 P) (c : ℝ) :
    (∫ u, (F u-c)^2 ∂P) = (∫ u, F u^2 ∂P)-2*c*(∫ u, F u ∂P)+c^2 := by
  have e (u : Ω) : (F u-c)^2 = F u^2-(2*c)*F u+c^2 := by ring
  have hI : Integrable (fun u => F u^2) P := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF
  have hL := (hF.integrable one_le_two).const_mul (2*c)
  simp_rw [e]
  let U (u : Ω) := F u^2-2*c*F u
  have iU : Integrable U P := hI.sub hL
  have hAdd : (∫ u, U u+c^2 ∂P) = (∫ u, U u ∂P)+(∫ _ in univ, c^2 ∂P) := by
    rw [Measure.restrict_univ]
    exact integral_add iU (integrable_const _)
  have hSub : (∫ u, U u ∂P) = (∫ u, F u^2 ∂P)-(∫ u, (2*c)*F u ∂P) := integral_sub hI hL
  change (∫ u, U u+c^2 ∂P) = _
  rw [hAdd,hSub,integral_const_mul,Measure.restrict_univ,integral_const,probReal_univ,one_smul]

private theorem frozen_rank_identity {n k : ℕ} {ρ center : ℝ} {f g : ℝ → ℝ}
    (hF : MemLp (Ranks.average (n := n) k f) 2 (uniformSample n)) :
    let P := uniformSample n
    let F : Reports n → ℝ := Ranks.average k f
    let G : Reports n → ℝ := Ranks.average k g
    let m := ∫ u, F u ∂P
    let mG := ∫ u, G u ∂P
    (∫ u, frozenLoss ρ center mG (F u) ∂P)+
      (1+ρ)*((∫ u, (G u)^2 ∂P)-mG^2)/4 =
      pairRankRisk n k ρ f g+ρ*(m-center)^2/4 := by
  let P := uniformSample n
  let F : Reports n → ℝ := Ranks.average k f
  let G : Reports n → ℝ := Ranks.average k g
  let m := ∫ u, F u ∂P
  let mG := ∫ u, G u ∂P
  have hI (c : ℝ) : Integrable (fun u => (F u-c)^2) P := by
    have h : MemLp (fun u => F u-c) 2 P := hF.sub (memLp_const c)
    exact (memLp_two_iff_integrable_sq h.aestronglyMeasurable).1 h
  change (∫ u, frozenLoss ρ center mG (F u) ∂P)+
      (1+ρ)*((∫ u, (G u)^2 ∂P)-mG^2)/4 =
      pairRankRisk n k ρ f g+ρ*(m-center)^2/4
  simp only [frozenLoss,integral_div]
  rw [integral_add (hI mG) ((hI center).const_mul _),integral_const_mul,
    integral_sq_sub_const hF mG,integral_sq_sub_const hF center]
  unfold pairRankRisk pairRiskFormula
  dsimp only [F,G,P,m,mG]
  ring

private theorem rankMean_range {n k : ℕ} (hk : 0 < k) (hn : k ≤ n)
    {f : ℝ → ℝ} (mf : Measurable f) (hf : ∀ x, f x ∈ Icc (0:ℝ) 8) :
    (∫ u, Ranks.average k f u ∂uniformSample n) ∈ Icc (0:ℝ) 8 := by
  have hI := (rankAverage_memLp hk hn mf hf).integrable one_le_two
  refine ⟨integral_nonneg fun u => (rankAverage_range hk hn hf u).1,?_⟩
  exact (integral_mono hI (integrable_const 8) fun u => (rankAverage_range hk hn hf u).2).trans_eq
    (by rw [integral_const,probReal_univ,one_smul])

theorem oneCut_round_pairRankRisk {n k : ℕ} (hk : 0 < k) (hn : k ≤ n+1) {ρ a b t low high : ℝ}
    (hρ : 0 ≤ ρ) (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a < b)
    (ht : t ∈ Icc a b)
    {l h g : ℝ → ℝ} (hl : Antitone l) (hh : Antitone h) (mg : Measurable g)
    (hl₀ : ∀ x, l x ∈ Icc (0:ℝ) 8) (hh₀ : ∀ x, h x ∈ Icc (0:ℝ) 8)
    (hg₀ : ∀ x, g x ∈ Icc (0:ℝ) 8) (hLU : ∀ x, l x ≤ h x)
    (hL : ∀ x ∈ Ico a b, l x = low) (hH : ∀ x ∈ Ico a b, h x = high) :
    ∃ s, (s = a ∨ s = b) ∧ pairRankRisk (n+1) k ρ (cutProfile t l h) g ≤
      pairRankRisk (n+1) k ρ (cutProfile s l h) g+
        oneCutRoundingCost ρ k (high-low) ((n+1:ℝ)*(b-a)) := by
  let P := uniformSample (n+1)
  let p := (t-a)/(b-a)
  let f (s : ℝ) := cutProfile s l h
  let F (s : ℝ) : Reports (n+1) → ℝ := Ranks.average k (f s)
  let G : Reports (n+1) → ℝ := Ranks.average k g
  let m (s : ℝ) := ∫ u, F s u ∂P
  let mG := ∫ u, G u ∂P
  let center := m t
  let A (s : ℝ) := ∫ u, frozenLoss ρ center mG (F s u) ∂P
  let B := (1+ρ)*((∫ u, (G u)^2 ∂P)-mG^2)/4
  let gap := (high-low)/k
  let mass := (n+1:ℝ)*(b-a)
  have hmem : a ∈ Ico a b := ⟨le_rfl,hab⟩
  have hGap : 0 ≤ high-low := sub_nonneg.mpr (by simpa only [hL a hmem,hH a hmem] using hLU a)
  have hg : 0 ≤ gap := div_nonneg hGap (by positivity)
  have af (s : ℝ) : Antitone (f s) := fun _ _ hxy =>
    cutProfile_antitoneOn (hl.antitoneOn univ) (hh.antitoneOn univ) (fun x (_ : x ∈ univ) => hLU x)
      s (mem_univ _) (mem_univ _) hxy
  have bf (s x : ℝ) : f s x ∈ Icc (0:ℝ) 8 := by
    unfold f cutProfile
    split_ifs
    · exact hh₀ x
    · exact hl₀ x
  have hF (s : ℝ) : MemLp (F s) 2 P := rankAverage_memLp hk hn (af s).measurable (bf s)
  have hCenter : center ∈ Icc (0:ℝ) 8 := rankMean_range hk hn (af t).measurable (bf t)
  have hOther : mG ∈ Icc (0:ℝ) 8 := rankMean_range hk hn mg hg₀
  have hRange (s : ℝ) (u : Reports (n+1)) : F s u ∈ Icc (0:ℝ) 8 :=
    rankAverage_range hk hn (bf s) u
  have mF (s : ℝ) : Measurable (F s) := average_meas _ k (af s).measurable
  have hStep (s : ℝ) (hs : s ∈ Icc a b) (u : Reports (n+1)) :
      F s u = F a u+gap*cappedCellCount k a s u := average_cutProfile_cell_update k hab.le hs hL hH u
  have hHigh u : F b u = F a u+gap*cappedCellCount k a b u := hStep b ⟨hab.le,le_rfl⟩ u
  have hMid u : F t u = F a u+gap*min (cellCount a t u) (cappedCellCount k a b u) := by
    rw [hStep t ht,cappedCellCount_of_subcell ht.1 ht.2]
  have hStableLo (i : Fin (n+1)) (u : Reports n) {x : ℝ} (hx : x ∈ Ico a b) :
      F a (i.insertNth x u) = F a (i.insertNth a u) := by
    apply antitone_average_insert_constant i u (af a)
    simp only [f,cutProfile,ite_eq_right hx.1.not_gt,lt_irrefl,ite_false,hL x hx,hL a hmem]
  have hStableHi (i : Fin (n+1)) (u : Reports n) {x : ℝ} (hx : x ∈ Ico a b) :
      F b (i.insertNth x u) = F b (i.insertNth a u) := by
    apply antitone_average_insert_constant i u (af b)
    simp only [f,cutProfile,ite_eq_left hx.2,ite_eq_left hab,hH x hx,hH a hmem]
  have h := integral_grid_frozen_rounding (k := k) hρ hCenter hOther ha hb hab ht hg
    (mF a) (mF t) (mF b) (hRange a) (hRange t) (hRange b) hHigh hMid hStableLo hStableHi
  have hFrozen : A t ≤ (1-p)*A a+p*A b+(1+ρ)*gap*mass^2/2 := h
  have hP : p ∈ Icc (0:ℝ) 1 :=
    ⟨div_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr hab.le),
      (div_le_one (sub_pos.mpr hab)).2 (sub_le_sub_right ht.2 _)⟩
  have hA (s : ℝ) : A s+B = pairRankRisk (n+1) k ρ (f s) g+ρ*(m s-center)^2/4 :=
    frozen_rank_identity (g := g) (hF s)
  have hOriginal : A t+B = pairRankRisk (n+1) k ρ (f t) g := by
    simpa [center] using hA t
  have hMean (s : ℝ) (hs : s = a ∨ s = b) : |m s-center| ≤ gap*mass := by
    have hPt (u : Reports (n+1)) : |F s u-F t u| ≤ gap*cellCount a b u := by
      have hs₁ := cappedCellCount_nonneg (n := n+1) (k := k) hab.le u
      have hs₂ := cappedCellCount_le_cellCount (n := n+1) (k := k) hab.le u
      have ht₁ := cappedCellCount_nonneg (n := n+1) (k := k) ht.1 u
      have ht₂ : cappedCellCount k a t u ≤ cappedCellCount k a b u := by
        rw [cappedCellCount_of_subcell ht.1 ht.2]
        exact min_le_right _ _
      rcases hs with hs|hs
      · rw [hs,hStep t ht,show F a u-(F a u+gap*cappedCellCount k a t u) =
          -(gap*cappedCellCount k a t u) by ring,abs_neg,abs_of_nonneg (mul_nonneg hg ht₁)]
        exact mul_le_mul_of_nonneg_left (ht₂.trans hs₂) hg
      · rw [hs,hStep t ht,hHigh,show F a u+gap*cappedCellCount k a b u-(F a u+gap*cappedCellCount k a t u) =
          gap*(cappedCellCount k a b u-cappedCellCount k a t u) by ring,
          abs_of_nonneg (mul_nonneg hg (sub_nonneg.mpr ht₂))]
        exact mul_le_mul_of_nonneg_left ((sub_le_self _ ht₁).trans hs₂) hg
    have iD := ((hF s).integrable one_le_two).sub ((hF t).integrable one_le_two)
    have iR : Integrable (cellCount (n := n+1) a b) P := Integrable.of_bound
      (cellCount_meas _ _).aestronglyMeasurable ((n+1:ℕ):ℝ) (ae_of_all _ fun u => by
        have h := cellCount_mem a b u
        rw [Real.norm_of_nonneg h.1]
        exact h.2)
    change |(∫ u, F s u ∂P)-(∫ u, F t u ∂P)| ≤ _
    rw [← integral_sub ((hF s).integrable one_le_two) ((hF t).integrable one_le_two)]
    refine abs_integral_le_integral_abs.trans ((integral_mono iD.abs (iR.const_mul gap) hPt).trans_eq ?_)
    rw [integral_const_mul,cellCount_mean ha hb hab.le]
    simp [mass,Nat.cast_add,Nat.cast_one]
  have hErr (s : ℝ) (hs : s = a ∨ s = b) :
      ρ*(m s-center)^2/4 ≤ ρ*((high-low)*mass/k)^2/4 := by
    have h₁ := pow_le_pow_left₀ (abs_nonneg _) (hMean s hs) 2
    rw [sq_abs] at h₁
    have h₂ := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h₁ hρ) (by norm_num : (0:ℝ) ≤ 4)
    simpa only [gap,div_mul_eq_mul_div] using h₂
  have hUse (s : ℝ) (hs : s = a ∨ s = b) (hS : (1-p)*A a+p*A b ≤ A s) :
      pairRankRisk (n+1) k ρ (f t) g ≤ pairRankRisk (n+1) k ρ (f s) g+
        oneCutRoundingCost ρ k (high-low) mass := by
    have hE := hErr s hs
    have hA' := hA s
    have he : (1+ρ)*gap*mass^2/2+ρ*((high-low)*mass/k)^2/4 =
        oneCutRoundingCost ρ k (high-low) mass := by unfold gap oneCutRoundingCost; ring
    linarith only [hFrozen,hS,hOriginal,hA',hE,he]
  rcases le_total (A a) (A b) with h|h
  · refine ⟨b,Or.inr rfl,hUse b (Or.inr rfl) ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hP.2)]
  · refine ⟨a,Or.inl rfl,hUse a (Or.inl rfl) ?_⟩
    linarith only [mul_le_mul_of_nonneg_left h hP.1]

end
end V8.RealModel.ScreenGrid
