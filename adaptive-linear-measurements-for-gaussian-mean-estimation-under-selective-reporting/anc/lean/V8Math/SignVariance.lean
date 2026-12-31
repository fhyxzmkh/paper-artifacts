import V8Math.CapScoreLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem mean_sq_sum {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g : Ω → ℝ}
    (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    (∫ x, (f x+g x)^2 ∂P) =
    (∫ x, f x^2 ∂P)+(∫ x, g x^2 ∂P)+2*(∫ x, f x*g x ∂P) := by
  have hj : Integrable (fun x => f x^2 + g x^2) P := hf.integrable_sq.add hg.integrable_sq
  have hk : Integrable (fun x => f x*g x) P := hf.integrable_mul hg
  simp_rw [show ∀ x, (f x+g x)^2 = f x^2+g x^2+2*(f x*g x) from fun x => by ring]
  rw [integral_add hj (hk.const_mul _),integral_add hf.integrable_sq hg.integrable_sq,
    integral_const_mul]

theorem mean_sq_center {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) (c : ℝ) :
    (∫ x, (f x-c)^2 ∂P) =
    (∫ x, f x^2 ∂P)+c^2-2*c*(∫ x, f x ∂P) := by
  have hi := hf.integrable (by norm_num)
  have hj : Integrable (fun x => f x^2+c^2) P := hf.integrable_sq.add (integrable_const _)
  simp_rw [show ∀ x, (f x-c)^2 = f x^2+c^2-2*c*f x from fun x => by ring]
  rw [integral_sub hj (hi.const_mul _),integral_add hf.integrable_sq (integrable_const _),
    integral_const_mul,integral_const,probReal_univ,one_smul]

theorem smoothSign_lp (v r : ℝ) : MemLp (smoothSign v r) 2 standardG :=
  MemLp.of_bound (smoothSign_cont v r).measurable.aestronglyMeasurable 1
    (ae_of_all _ fun _ => oddGaussianTail_bound _)

def mirroredSign (v r x : ℝ) := smoothSign v r x + smoothSign v (-r) x

theorem mirroredSign_lp (v r : ℝ) : MemLp (mirroredSign v r) 2 standardG :=
  (smoothSign_lp v r).add (smoothSign_lp v (-r))

variable {r : ℝ}

theorem mirroredSign_mean (v : ℝ) (hr : |r| < 0.8) :
    (∫ x, mirroredSign v r x ∂standardG) = 2*oddGaussianTail v := by
  have hn : |-r| < 0.8 := by rwa [abs_neg]
  unfold mirroredSign
  rw [integral_add ((smoothSign_lp v r).integrable (by norm_num))
    ((smoothSign_lp v (-r)).integrable (by norm_num)),smoothSign_mean v hr,smoothSign_mean v hn]
  ring

theorem mirroredSign_var (v : ℝ) (hr : |r| < 0.8) :
    (∫ x, (mirroredSign v r x-2*oddGaussianTail v)^2 ∂standardG) =
      (4/π) * ∫ t in (0:ℝ)..r^2, corrDensity v 1 t - corrDensity v (-1) t := by
  have hn : |-r| < 0.8 := by rwa [abs_neg]
  have hsub : uIcc 0 (r^2) ⊆ Icc (0:ℝ) 0.8 := by
    rw [uIcc_of_le (sq_nonneg r)]
    exact Icc_subset_Icc_right (by nlinarith [sq_abs r,abs_nonneg r])
  have hm : |(-1:ℝ)| = 1 := by norm_num
  have hx := smoothSign_cov v hm hr
  simp only [signProduct,neg_one_mul] at hx
  rw [mean_sq_center (mirroredSign_lp v r),mirroredSign_mean v hr,
    intervalIntegral.integral_sub ((corrDensity_cont v abs_one).mono hsub).intervalIntegrable
      ((corrDensity_cont v hm).mono hsub).intervalIntegrable]
  unfold mirroredSign
  rw [mean_sq_sum (smoothSign_lp v r) (smoothSign_lp v (-r)),
    smoothSign_square v hr,smoothSign_square v hn,neg_sq,hx]
  ring

end
end V8.RealModel
