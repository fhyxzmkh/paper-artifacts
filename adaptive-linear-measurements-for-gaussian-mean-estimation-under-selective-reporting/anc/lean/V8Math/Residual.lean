import V8Math.AuxMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def residual (b : κ → ι → ℝ) (t : ℝ) (r : (ι → ℝ) × ℝ) :=
  t*capBiasUnit + (atten b/10)*auxCoordinate b r

theorem residual_lp (b : κ → ι → ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    MemLp (residual b t) 2 (signInput ι t) := by
  let _ := signInput_prob ι ht
  exact (memLp_const _).add ((auxCoordinate_lp b ht).const_mul _)

theorem residual_second {b : κ → ι → ℝ} (ho : OrthoRows b) {t : ℝ} (ht : |t| ≤ 1) :
    (∫ r, (residual b t r)^2 ∂signInput ι t) =
      capSquare t + (atten b/10)^2*(1-(1-atten b^2)*capSquare t) := by
  let _ := signInput_prob ι ht
  have hi := auxCoordinate_lp b ht
  have h1 := (hi.integrable (by norm_num)).const_mul (2*(t*capBiasUnit)*(atten b/10))
  have h2 := hi.integrable_sq.const_mul ((atten b/10)^2)
  have e (r) : (residual b t r)^2 =
      (t*capBiasUnit)^2 +
        (2*(t*capBiasUnit)*(atten b/10)*auxCoordinate b r +
          (atten b/10)^2*(auxCoordinate b r)^2) := by unfold residual; ring
  have hs : Integrable (fun r => 2*(t*capBiasUnit)*(atten b/10)*auxCoordinate b r +
      (atten b/10)^2*(auxCoordinate b r)^2) (signInput ι t) := h1.add h2
  simp_rw [e]
  rw [integral_add (integrable_const _) hs,integral_add h1 h2,integral_const_mul,
    integral_const_mul,auxCoordinate_mean b ht,auxCoordinate_second ho ht,integral_const,
    probReal_univ,one_smul]
  unfold capSquare
  ring

def commonDecision (b : κ → ι → ℝ) (δ : (κ → ℝ) → ℝ) (z : κ → ℝ) :=
  δ (zExpand b z) - (atten b/10) * rowRead (shiftSlope b) z

theorem commonDecision_meas (b : κ → ι → ℝ) {δ : (κ → ℝ) → ℝ} (hm : Measurable δ) :
    Measurable (commonDecision b δ) := by
  have hh : Measurable (rowRead (shiftSlope b)) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).const_mul _
  have hz : Measurable (zExpand b) := by
    apply Measurable.of_eval
    intro j
    exact (measurable_pi_apply j).add (hh.const_mul _)
  exact (hm.comp hz).sub (hh.const_mul _)

theorem common_residual_identity (b : κ → ι → ℝ) (δ : (κ → ℝ) → ℝ) (t : ℝ)
    (r : (ι → ℝ) × ℝ) :
    fixedOutput b δ (commonShift r.2 r.1) - priorLocation (t*capBiasUnit) r.2 =
      commonDecision b δ (zValue b r.1 r.2) - residual b t r := by
  rw [commonDecision,zValue_recovers,residual,auxCoordinate,priorLocation]
  change δ (observeRows b (commonShift r.2 r.1)) - _ = _
  linear_combination rotation_recovers_G b r.1 r.2 / 10

theorem residual_baseline {b : κ → ι → ℝ} (ho : OrthoRows b) {t x : ℝ}
    (hx : 0 < x) (he : x ≤ 1) (ht : |t| = x) :
    capSquare x * (1 + (1-capSquare x)*(atten b/(10*(x*capBiasUnit)))^2) ≤
      ∫ r, (residual b t r)^2 ∂signInput ι t := by
  have hb := biasUnit_pos
  have ht2 : capSquare t = capSquare x := by
    rw [capSquare,capSquare,← ht,sq_abs]
  have hv : capSquare x * (atten b/(10*(x*capBiasUnit)))^2 = (atten b/10)^2 := by
    unfold capSquare
    field_simp
  rw [residual_second ho (ht.le.trans he),ht2,mul_add,mul_one,mul_left_comm,
    hv,mul_comm (1-capSquare x)]
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  have h0 : 0 ≤ capSquare x := by unfold capSquare; positivity
  nlinarith [mul_nonneg (sq_nonneg (atten b)) h0]

end
end V8.RealModel
