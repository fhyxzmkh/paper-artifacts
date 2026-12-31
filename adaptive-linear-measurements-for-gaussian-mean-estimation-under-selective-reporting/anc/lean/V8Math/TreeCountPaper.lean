import V8Math.TreeCountBudget
import V8Math.TreeUpperUniform

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 1100000

namespace V8.RealModel
noncomputable section
namespace Search

theorem uniform_subset_tree_upper :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ (N m r : ℕ) (ε : ℝ),
      1 ≤ r → m ≤ N → ε ∈ Ioc (0:ℝ) (1/2) → B ≤ m*ε^2 →
      let x := logScale (m*ε^2)
      let z := logScale (effective N m (r-1) x*ε^2)
      subsetMinimax N m r ε ≤ riskSeries ε z+C*ε^2/x^4 := by
  obtain ⟨D,T,hD,hT,hTree⟩ := tree_upper_uniform (ξ:=1) (by norm_num)
  have hD0 : 0 < D := by linarith
  let α := 1/(224*D)
  have hα : 0 < α := by dsimp [α]; positivity
  have hα1 : α ≤ 1/8 := (div_le_iff₀ (by positivity : 0 < 224*D)).mpr (by linarith only [hD])
  have hDα : 112*D*α ≤ 1 := by
    have heq : 112*D*α = 1/2 := by unfold α; field_simp; ring
    rw [heq]
    norm_num
  let K := -2*log (α/32)
  have hK : 0 ≤ K := by
    have hk := log_nonpos (show 0 ≤ α/32 by positivity) (by linarith only [hα1] : α/32 ≤ 1)
    dsimp only [K]
    linarith only [hk]
  let K' := K+6*log 4
  have hK' : 0 ≤ K' := add_nonneg hK (mul_nonneg (by norm_num) (log_nonneg (by norm_num)))
  let C := 4*((24+2*K')^2+K')
  have hC : 0 < C := by dsimp only [C]; positivity
  let L := max (256:ℝ) (2*√K)
  obtain ⟨B₀,hB₀⟩ := eventually_atTop.1 (logScale_tendsto.eventually (eventually_ge_atTop L))
  refine ⟨C,hC,?_⟩
  filter_upwards [eventually_ge_atTop (max 1 (max B₀ (max (2/α) (8*tailIndex T/α))))] with B hB
  intro N m r ε hr hNm he hNmε
  obtain ⟨l,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : r ≠ 0)
  have hmε : (max 1 (max B₀ (max (2/α) (8*tailIndex T/α)))) ≤ m*ε^2 := hB.trans hNmε
  let x := logScale (m*ε^2)
  have hxL : L ≤ x := hB₀ _ (((le_max_left _ _).trans (le_max_right _ _)).trans hmε)
  have hx : 256 ≤ x := (le_max_left _ _).trans hxL
  have hx1 : 1 ≤ x := by linarith
  have hxK : K ≤ x^2/4 := by
    have h₁ : 2*√K ≤ x := (le_max_right _ _).trans hxL
    have h₂ := pow_le_pow_left₀ (by positivity) h₁ 2
    rw [mul_pow,sq_sqrt hK] at h₂
    linarith only [h₂]
  let e := effective N m l x
  let zz := logScale (e*ε^2)
  let hw : LinearWindow N m l ε x zz := window_of_log hNm he ((le_max_left _ _).trans hmε) hx l
  have heGe : (m:ℝ) ≤ e := effective_ge l hNm hx1
  have he0 : 0 < e := by
    have h : (1:ℝ) ≤ m*ε^2 := (le_max_left _ _).trans hmε
    have h' : 0 < (m:ℝ) := by by_contra! hn; nlinarith only [h,mul_nonpos_of_nonpos_of_nonneg hn (sq_nonneg ε)]
    exact h'.trans_le heGe
  let n := ⌊α*e⌋₊
  have hm1 : 2/α ≤ m*ε^2 := ((le_max_left _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hmε
  have hε1 : ε^2 ≤ 1 := by nlinarith only [he.1,he.2,pow_le_pow_left₀ he.1.le he.2 2]
  have hm2 : 2/α ≤ (m:ℝ) := hm1.trans (mul_le_of_le_one_right (Nat.cast_nonneg m) hε1)
  obtain ⟨hn,hLn,hUn⟩ := scaled_floor_window hw hα hα1 hm2
  let t := fixedThreshold n ε
  have hs : FixedSite n ε t := fixedThreshold_spec he hn
  have htT : T ≤ t := by
    have hn0 : 8*tailIndex T/α ≤ m*ε^2 :=
      ((le_max_right _ _).trans ((le_max_right _ _).trans (le_max_right _ _))).trans hmε
    have ha := (div_le_iff₀ hα).mp hn0
    have hLower : 4*tailIndex T ≤ (n:ℝ)*ε^2 := by
      calc
        _ ≤ (α/2)*(m*ε^2) := by linarith only [ha]
        _ ≤ (α/2)*(e*ε^2) := mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right heGe (sq_nonneg _)) (by positivity)
        _ = ((α/2)*e)*ε^2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hLn (sq_nonneg _)
    by_contra! hh
    have hm := tailIndex_mono (show t ∈ Ici (0:ℝ) from hs.1.le)
      (mem_Ici.mpr (show 0 ≤ T by linarith only [hT])) hh
    linarith only [hm,hs.lower_index he,hLower]
  let zone : Ranks.Zone n ε t := ⟨he,hs,hT.trans htT⟩
  have hLog : |t^2-zz^2+6*log t| ≤ K := fixedSite_rescaled_log hs he he0 hα hα1 hLn hUn hw.target
  obtain ⟨htx,_,hZ⟩ := threshold_log_window (by linarith only [hx] : 4 ≤ x)
    zone.big hw.z_lower hw.z_sq hxK hLog
  have hAt := hTree zone htT l
  let c := treeParameters n l ε t D
  obtain ⟨hReports,hQueries⟩ := scaled_tree_fits hw zone.big htx hD0 hα hα1 hDα hUn hAt.2.2.1 hAt.2.2.2.1
  let q₀ := c.strategy.reportPrefix N
  let q := q₀.padQueries hQueries
  have hFit : q.Fits (l+1) := QueryStrategy.padQueries_fits (QueryStrategy.reportPrefix_fits hAt.1) _
  have hSubset : q.Subsets := QueryStrategy.padQueries_subsets (QueryStrategy.reportPrefix_subsets hAt.2.1) _
  have hR : q.risk ε = c.strategy.risk ε :=
    (q₀.padQueries_risk hQueries ε).trans (c.strategy.reportPrefix_risk hReports ε)
  have hh := (subset_le hFit hSubset ε).trans (hR.symm ▸ hAt.2.2.2.2)
  have hScalar := threshold_risk_window he hx1 hw.z_lower hw.z_upper htx hK' hZ
  simp only [Nat.succ_sub_one]
  exact hh.trans hScalar

theorem uniform_batch_count_expansion :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ B : ℝ in atTop, ∀ (N m r : ℕ) (ε : ℝ),
      1 ≤ r → r ≤ m → m ≤ N → ε ∈ Ioc (0:ℝ) (1/2) → B ≤ m*ε^2 →
      let x := logScale (m*ε^2)
      let z := logScale (effective N m (r-1) x*ε^2)
      |batchMinimax N m r ε-riskSeries ε z| ≤ C*ε^2/x^4 ∧
        subsetMinimax N m r ε ≤ riskSeries ε z+C*ε^2/x^4 := by
  obtain ⟨C,hC,hU⟩ := uniform_subset_tree_upper
  refine ⟨max C (2^79),hC.trans_le (le_max_left _ _),?_⟩
  filter_upwards [hU,uniform_risk_lower] with B hUp hLo
  intro N m r ε hr _ hm he hB
  let x := logScale (m*ε^2)
  let z := logScale (effective N m (r-1) x*ε^2)
  have hL := hLo N m r ε hr hm he hB
  have hU' := hUp N m r ε hr hm he hB
  have ha (E : ℝ) (hE : E ≤ max C (2^79)) :
      E*ε^2/x^4 ≤ max C (2^79)*ε^2/x^4 := div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right hE (sq_nonneg _)) (by positivity)
  have hU'' := hU'.trans (add_le_add le_rfl (ha C (le_max_left _ _)))
  refine ⟨abs_le.mpr ⟨?_,?_⟩,hU''⟩
  · have h := hL.trans (ha (2^79) (le_max_right _ _))
    linarith only [h]
  · have h := (batch_le_subset N m r ε).trans hU''
    linarith only [h]

end Search
end
end V8.RealModel
