import V8Math.PathPayoff
import V8Math.PriorSquare

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type} [MeasurableSpace X] {f : X → ℝ} {a : ℝ}

def pathUse (f : X → ℝ) (t : ℝ) (x : X) := pathPay t (f x)
def pathCharge (f : X → ℝ) (t : ℝ) (x : X) := -(pathUse f t x)^2/4

theorem path_use (ha : a ∈ pathInterval) (mf : Measurable f) :
    BoundedPath a (pathUse f) (pathCharge f a) := by
  have hm (t : ℝ) : Measurable (pathUse f t) := by
    unfold pathUse pathPay pathDen;fun_prop
  refine ⟨hm,((hm _).pow_const _).neg.div_const _,fun x => path_pay_deriv
    (path_near_bound ha (mem_of_mem_nhds (path_mem a))) _,16,fun x => ?_⟩
  exact ⟨fun _ ht => (path_pay_bound (path_near_bound ha ht) (f x)).trans (by norm_num),
    fun _ ht _ hu => path_pay_diff (path_near_bound ha ht) (path_near_bound ha hu) _⟩

omit [MeasurableSpace X] in
theorem path_charge_bounded (ha : a ∈ pathInterval) (f : X → ℝ) :
    UniformBound (pathCharge f a) := by
  refine ⟨16,by norm_num,fun x => ?_⟩
  have ht := path_near_bound ha (mem_of_mem_nhds (path_mem a))
  have hh := pow_le_pow_left₀ (abs_nonneg _) (path_pay_bound ht (f x)) 2
  rw [pathCharge,pathUse,abs_div,abs_neg,abs_pow,abs_of_pos (by norm_num : (0:ℝ) < 4)]
  linarith only [hh]

theorem path_complete_square {P : Measure X} [IsProbabilityMeasure P] {S : X → ℝ}
    (hf : MemLp f 2 P) (hs : MemLp S 2 P) :
    (∫ x, -(f x)^2/4 ∂P)+(∫ x, f x*S x ∂P) ≤ ∫ x, (S x)^2 ∂P := by
  rw [integral_div,integral_neg]
  linarith only [score_quadratic hf hs (1/2)]

theorem path_endpoint_bound {F d : ℝ → ℝ} {K : ℝ}
    (hf : ∀ t ∈ pathInterval, HasDerivWithinAt F (d t) pathInterval t)
    (hd : ∀ t ∈ pathInterval, d t ≤ K) : F 1-F (-1) ≤ 2*K := by
  have hh (t : ℝ) (ht : t ∈ pathInterval) :
      HasDerivWithinAt (fun x => K*x-F x) (K-d t) pathInterval t := by
    simpa only [mul_one] using! (((hasDerivAt_id' t).const_mul K).hasDerivWithinAt.sub (hf t ht))
  have hm := monotoneOn_of_hasDerivWithinAt_nonneg (convex_Icc (-1:ℝ) 1)
    (fun t ht => (hh t ht).continuousWithinAt)
    (fun t ht => (hh t (interior_subset ht)).mono interior_subset)
    (fun t ht => sub_nonneg.mpr (hd t (interior_subset ht)))
  have he := hm (left_mem_Icc.mpr (by norm_num)) (right_mem_Icc.mpr (by norm_num))
    (by norm_num)
  linarith

end
end V8.RealModel
