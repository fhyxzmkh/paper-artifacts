import V8Math.SignConditional

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a ε z : ℝ}

theorem upperPairWeight_meas {Ω : Type} [MeasurableSpace Ω] (ε : ℝ) {a x : Ω → ℝ}
    (ma : Measurable a) (mx : Measurable x) :
    Measurable (fun y => upperPairWeight (a y) ε (x y)) := by
  have hm := pairWeight_meas (-ε)
  unfold upperPairWeight tiltTranslate shiftLikelihood
  fun_prop

theorem groupWeight_joint (ε : ℝ) :
    Measurable (fun p : ℝ × Group3 => groupWeight p.1 ε p.2) :=
  (upperPairWeight_meas ε measurable_fst measurable_snd.fst).mul
    ((upperPairWeight_meas ε measurable_fst measurable_snd.snd.fst).mul
      (upperPairWeight_meas ε measurable_fst measurable_snd.snd.snd))

theorem groupWeight_average_meas (ε : ℝ) {f : Group3 → ℝ} (mf : Measurable f) :
    Measurable (fun a => ∫ p, f p*groupWeight a ε p ∂groupG) := by
  have hm : Measurable (fun p : ℝ × Group3 => f p.2*groupWeight p.1 ε p.2) :=
    (mf.comp measurable_snd).mul (groupWeight_joint ε)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := groupG)).measurable

theorem signA_meas (ε : ℝ) : Measurable (fun a => signA a ε) :=
  (groupWeight_average_meas ε groupT_meas).div_const _

theorem signB_meas (ε : ℝ) : Measurable (fun a => signB a ε) :=
  groupWeight_average_meas ε (groupT_meas.pow_const (2:ℕ))

theorem groupT_rms : rms groupG groupT ≤ 0.38 := by
  rw [rms,groupT_second]
  exact Real.sqrt_le_iff.mpr ⟨by norm_num,capInfo_bounds.2.le.trans (by norm_num)⟩

theorem centerT_rms : rms groupG centerT ≤ 0.355 := groupT_centered_norm.le

theorem signA_error (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) (hp : 0 < ε) :
    |signA a ε + capInfo| ≤ (ε^2*0.38)*rms groupG (groupRest a ε) := by
  rw [signA_exact ha he hp,abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
  exact mul_le_mul_of_nonneg_left
    ((integral_cauchy groupT_lp.second (groupRest_lp ha he)).trans
      (mul_le_mul_of_nonneg_right groupT_rms (rms_nonneg _ _))) (sq_nonneg _)

theorem signA_bound (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) (hp : 0 < ε) :
    |signA (pairC*z) ε| < 0.15 := by
  have hx := (signA_error (pairC_near hz) he hp).trans (mul_le_mul
    (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le he.2 2) (by norm_num : (0:ℝ) ≤ 0.38))
    (groupRest_max hz he).le (rms_nonneg _ _) (by norm_num))
  obtain ⟨h1,h2⟩ := abs_le.mp hx
  exact abs_lt.mpr ⟨by linarith only [h1,capInfo_bounds.2],by linarith only [h2,capInfo_bounds.1]⟩

theorem signB_error (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    |signB a ε-capInfo| ≤
      (ε^2*0.355)*(rms groupG (groupQuad a) + ε*rms groupG (groupRest a ε)) := by
  rw [signB_exact ha he,abs_mul,abs_of_nonneg (sq_nonneg _),mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_of_nonneg he.1,mul_add,mul_left_comm (0.355:ℝ) ε]
  have h1 : MemLp (groupQuad a) 2 groupG := (edge_quadratic a).cycleLp
  exact add_le_add ((integral_cauchy centerT_lp h1).trans
    (mul_le_mul_of_nonneg_right centerT_rms (rms_nonneg _ _)))
    (mul_le_mul_of_nonneg_left ((integral_cauchy centerT_lp (groupRest_lp ha he)).trans
      (mul_le_mul_of_nonneg_right centerT_rms (rms_nonneg _ _))) he.1)

end
end V8.RealModel
