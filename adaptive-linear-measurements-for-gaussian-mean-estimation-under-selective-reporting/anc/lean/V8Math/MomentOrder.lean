import V8Math.SeriesOrder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℝ}

theorem gaussian_exp_abs_lp (t : ℝ) :
    MemLp (fun x => Real.exp |t*x|) 2 standardG := by
  have hi : Integrable (fun x => Real.exp (t*x)^2) standardG := by
    simp_rw [sq,← Real.exp_add,← two_mul,← mul_assoc]
    exact integrable_exp_mul_gaussianReal _
  have hj : Integrable (fun x => Real.exp (-(t*x))^2) standardG := by
    simp_rw [sq,← Real.exp_add,← two_mul,← neg_mul,← mul_assoc]
    exact integrable_exp_mul_gaussianReal _
  have hm (s : ℝ) : Measurable (fun x => Real.exp (s*x)) := by fun_prop
  have hp : MemLp (fun x => Real.exp (t*x)) 2 standardG :=
    (memLp_two_iff_integrable_sq (hm t).aestronglyMeasurable).mpr hi
  have hn : MemLp (fun x => Real.exp (-(t*x))) 2 standardG :=
    (memLp_two_iff_integrable_sq (by fun_prop)).mpr hj
  apply (hp.add hn).mono' (by fun_prop)
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_of_pos (Real.exp_pos _)]
    exact Real.exp_abs_le _

theorem integrated_taylor (hf : MemLp f 2 standardG) (t : ℝ) :
    HasSum (fun n : ℕ => ((∫ x, f x*x^n ∂standardG)/n.factorial)*t^n)
      (∫ x, f x * Real.exp (t*x) ∂standardG) := by
  let F := fun (n : ℕ) (x : ℝ) => f x*((t*x)^n/n.factorial)
  let bound := fun (n : ℕ) (x : ℝ) => |f x| * (|t*x|^n/n.factorial)
  have hF (n) : AEStronglyMeasurable (F n) standardG :=
    hf.aestronglyMeasurable.mul (by fun_prop)
  have hb (x : ℝ) : HasSum (fun n => bound n x) (|f x| * Real.exp |t*x|) :=
    (exp_series_sum _).mul_left _
  have hbi : Integrable (fun x => ∑' n, bound n x) standardG := by
    simp_rw [fun x => (hb x).tsum_eq]
    exact hf.abs.integrable_mul (gaussian_exp_abs_lp t)
  have hs := hasSum_integral_of_dominated_convergence bound hF
    (fun n => ae_of_all _ fun y => by simp [F,bound,Real.norm_eq_abs,abs_mul])
    (ae_of_all _ fun x => (hb x).summable) hbi
    (ae_of_all _ fun x => (exp_series_sum (t*x)).mul_left (f x))
  apply hs.congr_fun
  intro n
  have e (x : ℝ) : F n x = (f x*x^n)/n.factorial*t^n := by
    rw [show F n x = f x*((t*x)^n/n.factorial) by rfl,mul_pow]
    ring
  simp_rw [e,integral_mul_const,integral_div]

def gaussianTransform (f : ℝ → ℝ) (t : ℝ) :=
  ∫ y, f y * shiftLikelihood t y ∂standardG

theorem moments_give_order (hf : MemLp f 2 standardG) {k : ℕ}
    (hm : ∀ n < k, (∫ x, f x*x^n ∂standardG) = 0) :
    StartsAt k (gaussianTransform f) := by
  have h : StartsAt k (fun t => ∫ x, f x * Real.exp (t*x) ∂standardG) := by
    exact ⟨fun n => (∫ x, f x*x^n ∂standardG)/n.factorial,
      fun n hn => by simp only [hm n hn,zero_div],integrated_taylor hf⟩
  have e : gaussianTransform f =
      fun t => (∫ x, f x * Real.exp (t*x) ∂standardG)*Real.exp (-t^2/2) := by
    funext t
    rw [gaussianTransform,← integral_mul_const]
    apply integral_congr_ae
    exact ae_of_all _ fun x => by
      simp only [shiftLikelihood,mul_assoc,← Real.exp_add,neg_div,sub_eq_add_neg]
  rw [e]
  exact h.mul negative_square_exp_order

theorem tensorCoeff_zero {j k : ℕ} (hj : 0 < j) (hf : MemLp f 2 standardG)
    (hm : ∀ n < k, (∫ x, f x*x^n ∂standardG) = 0) {n : ℕ} (hn : n < j*k) :
    gaussianSeries (sumTensor hj hf) n = 0 := by
  have h := ((moments_give_order hf hm).scale (√(j:ℝ))⁻¹).pow j
  refine h.coeff (v := fun n => gaussianSeries (sumTensor hj hf) n) (fun t => ?_) hn
  have h' := lp.hasSum_inner (𝕜 := ℝ) (gaussianSeries (tiltVector t))
    (gaussianSeries (sumTensor hj hf))
  rw [LinearIsometry.inner_map_map, sumTensor_transform,gaussianSeries_tilt,div_eq_inv_mul] at h'
  simp only [RCLike.inner_apply,conj_trivial] at h'
  exact h'

end
end V8.RealModel
