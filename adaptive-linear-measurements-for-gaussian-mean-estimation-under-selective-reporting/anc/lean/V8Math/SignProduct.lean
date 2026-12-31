import V8Math.SignMeans

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def signProduct (v b t x : ℝ) := smoothSign v t x * smoothSign v (b*t) x

def signProductD (v b t x : ℝ) :=
  signChange v t x * smoothSign v (b*t) x + b * (signChange v (b*t) x * smoothSign v t x)

variable {r b : ℝ}

theorem signProduct_meas (v b r : ℝ) : Measurable (signProduct v b r) :=
  (smoothSign_cont v r).measurable.mul (smoothSign_cont v (b*r)).measurable

theorem signProduct_int (v b r : ℝ) : Integrable (signProduct v b r) standardG :=
  ((smoothSign_bd v r).mul (smoothSign_bd v (b*r))).integrable (signProduct_meas _ _ _)

theorem signProductD_meas (v b r : ℝ) : Measurable (signProductD v b r) :=
  ((signChange_meas v r).mul (smoothSign_cont v (b*r)).measurable).add
    (((signChange_meas v (b*r)).mul (smoothSign_cont v r).measurable).const_mul _)

theorem signProductD_bound (v x : ℝ) (hb : |b| = 1) (hr : |r| ≤ 0.8) :
    |signProductD v b r x| ≤ 4*|x|+4 := by
  have hs : |b*r| ≤ 0.8 := by rwa [abs_mul,hb,one_mul]
  have he (a t : ℝ) (ha : |a| ≤ 0.8) :
      |signChange v a x * smoothSign v t x| ≤ 2*|x|+2 := by
    rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (oddGaussianTail_bound _)).trans
      (signChange_bound v x ha)
  apply (abs_add_le _ _).trans
  rw [abs_mul b,hb,one_mul]
  linarith [he r (b*r) hr,he (b*r) r hs]

theorem signProduct_deriv (v x : ℝ) (hb : |b| = 1) (hr : |r| ≤ 0.8) :
    HasDerivAt (fun t => signProduct v b t x) (signProductD v b r x) r := by
  have hs : |b*r| ≤ 0.8 := by rwa [abs_mul,hb,one_mul]
  have h := (smoothSign_r v x hr).mul ((smoothSign_r v x hs).comp r
    ((hasDerivAt_id' r).const_mul b))
  convert h using 1
  · rfl
  · simp only [Function.comp_apply,signProductD]
    ring

theorem signProduct_expect_deriv (v : ℝ) (hb : |b| = 1) (hr : |r| < 0.8) :
    HasDerivAt (fun t => ∫ x, signProduct v b t x ∂standardG)
      (2*b*r*(∫ x, signKernel v r x * signKernel v (b*r) x ∂standardG)) r := by
  have hs : |b*r| ≤ 0.8 := by rw [abs_mul,hb,one_mul];exact hr.le
  have hd := sign_local_deriv (F := signProduct v b) (G := signProductD v b) hr
    (signProduct_meas _ _) (signProduct_int _ _ _) (signProductD_meas _ _ _)
    (fun t ht x => signProductD_bound v x hb ht)
    (fun t ht x => signProduct_deriv v x hb ht)
  have hi := (smoothSign_bd v (b*r)).mul_integrable (smoothSign_cont _ _).measurable
    (signChange_int v hr.le)
  have hj := (smoothSign_bd v r).mul_integrable (smoothSign_cont _ _).measurable
    (signChange_int v hs)
  have he : (∫ x, signKernel v (b*r) x * signKernel v r x ∂standardG) =
      ∫ x, signKernel v r x * signKernel v (b*r) x ∂standardG :=
    integral_congr_ae (ae_of_all _ fun x => mul_comm _ _)
  unfold signProductD at hd
  rw [integral_add hi (hj.const_mul b),integral_const_mul,signChange_cross v _ hr.le hs,
    signChange_cross v _ hs hr.le,he] at hd
  convert hd using 1
  ring

end
end V8.RealModel
