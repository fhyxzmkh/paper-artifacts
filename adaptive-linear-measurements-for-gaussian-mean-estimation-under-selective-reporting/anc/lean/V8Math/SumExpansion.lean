import V8Math.SmoothVector

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem partialFraction {j b : ℕ} (hj : 0 < j) (hjb : j ≤ b) :
    (j:ℝ)/b ∈ Icc (0:ℝ) 1 := by
  have hb : 0 < b := hj.trans_le hjb
  exact ⟨by positivity,(div_le_one (by positivity : 0 < (b:ℝ))).mpr (by exact_mod_cast hjb)⟩

/-- Contribution of one j-fold product, after projecting on the full sum. -/
def partialTensor (b j : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 standardG) : LineL2 :=
  if h : 0 < j ∧ j ≤ b then
    smoothVector (partialFraction h.1 h.2) (sumTensor h.1 hf)
  else tiltVector 0

theorem partialTensor_transform {b j : ℕ} (hj : j ≤ b)
    {f : ℝ → ℝ} (hf : MemLp f 2 standardG) (t : ℝ) :
    inner ℝ (tiltVector t) (partialTensor b j hf) =
      (gaussianTransform f (t/√(b:ℝ)))^j := by
  by_cases h0 : 0 < j
  · rw [partialTensor,dite_eq_left ⟨h0,hj⟩,smoothVector_transform,sumTensor_transform,
      Real.sqrt_div (by positivity)]
    have hb := h0.trans_le hj
    have he : √(j:ℝ)/√(b:ℝ)*t/√(j:ℝ) = t/√(b:ℝ) := by field_simp
    rw [he]
    rfl
  · have hz : j = 0 := by omega
    simp [partialTensor,hz,inner_tiltVector]

theorem partialTensor_norm {b j k : ℕ} (hj : 0 < j) (hjb : j ≤ b)
    {f : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (hm : ∀ n < k, (∫ x, f x*x^n ∂standardG) = 0) :
    ‖partialTensor b j hf‖ ≤ ‖hf.toLp f‖^j * (√((j:ℝ)/b))^(j*k) := by
  rw [partialTensor,dite_eq_left ⟨hj,hjb⟩,mul_comm]
  apply (smoothVector_bound _ (fun _ hn => tensorCoeff_zero hj hf hm hn)).trans
  exact mul_le_mul_of_nonneg_left (sumTensor_bound hj hf) (by positivity)

def addSignal (f : ℝ → ℝ) (x : ℝ) := f x + 1

theorem addSignal_lp {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    MemLp (addSignal f) 2 standardG := hf.add (memLp_const _)

theorem addSignal_transform {f : ℝ → ℝ} (hf : MemLp f 2 standardG) (t : ℝ) :
    gaussianTransform (addSignal f) t = gaussianTransform f t + 1 := by
  have hi : Integrable (fun x => f x * shiftLikelihood t x) standardG :=
    hf.integrable_mul (shiftLikelihood_lp t)
  have ht : Integrable (shiftLikelihood t) standardG := (standardG_tilt t).1
  simp only [gaussianTransform,addSignal,add_mul,one_mul]
  rw [integral_add hi ht]
  exact congrArg _ (standardG_tilt t).2

theorem tensor_binomial {b : ℕ} (hb : 0 < b) {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    sumTensor hb (addSignal_lp hf) =
      ∑ j ∈ Finset.range (b+1), (b.choose j : ℝ) • partialTensor b j hf := by
  apply inner_total_ext tiltVector_span
  intro t
  rw [sumTensor_transform,inner_sum]
  change gaussianTransform (addSignal f) (t/√(b:ℝ)) ^ b = _
  rw [addSignal_transform hf,add_pow]
  refine Finset.sum_congr rfl fun i hi => ?_
  have hle : i ≤ b := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  rw [inner_smul_right,partialTensor_transform hle,one_pow]
  ring

theorem tensor_excess_bound {b : ℕ} (hb : 0 < b) {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    ‖sumTensor hb (addSignal_lp hf) - tiltVector 0‖ ≤
      ∑ j ∈ Finset.range b, (b.choose (j+1) : ℝ) * ‖partialTensor b (j+1) hf‖ := by
  rw [tensor_binomial hb hf,Finset.sum_range_succ']
  have e : (b.choose 0 : ℝ) • partialTensor b 0 hf = tiltVector 0 := by
    simp [partialTensor]
  rw [e,add_sub_cancel_right]
  refine (norm_sum_le _ _).trans ?_
  refine Finset.sum_le_sum fun i _ => ?_
  rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ (b.choose (i+1):ℝ))]

end
end V8.RealModel
