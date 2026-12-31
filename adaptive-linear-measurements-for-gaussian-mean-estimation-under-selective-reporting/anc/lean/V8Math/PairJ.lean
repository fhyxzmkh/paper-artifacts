import V8Math.AbsTailMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pairJ (x : ℝ) := 4*oddGaussianTail x^2 + 2*pairQ x
def pairK (x : ℝ) := |oddGaussianTail x| ^ 2 + |oddGaussianTail x|
def centeredPairJ (x : ℝ) := pairJ x - 4/3

theorem pairJ_meas : Measurable pairJ := by
  have h := oddGaussianTail_meas
  have h' := pairQ_meas
  unfold pairJ
  fun_prop

theorem pairJ_eq (x : ℝ) : pairJ x = 4*pairK x - 2 := by
  rw [pairJ,pairK,pairQ,sq_abs]
  ring

theorem pairJ_even (x : ℝ) : pairJ (-x) = pairJ x := by
  rw [pairJ,pairJ,oddGaussianTail_odd,pairQ_even,neg_sq]

theorem pairK_int : Integrable pairK standardG := by
  unfold pairK
  simpa only [pow_one,Pi.add_def] using
    (oddGaussianTail_abs_int 2).add (oddGaussianTail_abs_int 1)

theorem pairK_mean : (∫ y, pairK y ∂standardG) = 5/6 := by
  have h1 := oddGaussianTail_abs_int 1
  have e1 := oddGaussianTail_abs_moment 1
  simp only [pow_one] at h1 e1
  unfold pairK
  rw [integral_add (oddGaussianTail_abs_int 2) h1,oddGaussianTail_abs_moment,e1]
  norm_num

theorem pairK_second : (∫ y, pairK y^2 ∂standardG) = 1/5+1/2+1/3 := by
  have e (y) : pairK y^2 =
      |oddGaussianTail y| ^ 4 + 2 * |oddGaussianTail y| ^ 3 + |oddGaussianTail y| ^ 2 := by
    unfold pairK
    ring
  have h : Integrable (fun y => |oddGaussianTail y| ^ 4 + 2 * |oddGaussianTail y| ^ 3) standardG :=
    (oddGaussianTail_abs_int 4).add ((oddGaussianTail_abs_int 3).const_mul _)
  simp_rw [e]
  rw [integral_add h (oddGaussianTail_abs_int 2),
    integral_add (oddGaussianTail_abs_int 4) ((oddGaussianTail_abs_int 3).const_mul _),
    integral_const_mul,oddGaussianTail_abs_moment,oddGaussianTail_abs_moment,oddGaussianTail_abs_moment]
  norm_num

theorem pairJ_mean : (∫ y, pairJ y ∂standardG) = 4/3 := by
  simp_rw [pairJ_eq]
  rw [integral_sub (pairK_int.const_mul _) (integrable_const _),integral_const_mul,pairK_mean,
    integral_const,probReal_univ,one_smul]
  norm_num

theorem pairK_lp : MemLp pairK 2 standardG :=
  MemLp.of_bound pairK_int.aestronglyMeasurable 2 (ae_of_all _ fun y => by
    unfold pairK
    rw [Real.norm_of_nonneg (by positivity)]
    nlinarith [oddGaussianTail_bound y,abs_nonneg (oddGaussianTail y)])

theorem pairJ_lp : MemLp pairJ 2 standardG := by
  rw [show pairJ = fun x => 4*pairK x-2 from funext pairJ_eq]
  exact (pairK_lp.const_mul 4).sub (memLp_const _)

theorem centeredPairJ_lp : MemLp centeredPairJ 2 standardG :=
  pairJ_lp.sub (memLp_const (4/3:ℝ))

theorem pairJ_variance :
    (∫ x, centeredPairJ x^2 ∂standardG) = 16*(1/5+1/2+1/3-25/36) := by
  have he (x) : centeredPairJ x = 4*pairK x + (-10/3)*1 := by
    rw [centeredPairJ,pairJ_eq]
    ring
  simp_rw [he]
  rw [gaussian_square_mix pairK_lp (memLp_const 1),pairK_second]
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,pairK_mean]
  norm_num

end
end V8.RealModel
