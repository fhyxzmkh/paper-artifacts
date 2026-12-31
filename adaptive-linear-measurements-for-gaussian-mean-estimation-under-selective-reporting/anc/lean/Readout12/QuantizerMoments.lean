import Readout12.Quantizer
import Readout12.Weight
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel.Readout12

noncomputable section

theorem gridStep_scale (s r : ℝ) : gridStep (s*r) = s*gridStep r := by
  unfold gridStep
  ring

theorem gridPosition_scale {s : ℝ} (hs : 0 < s) (r x : ℝ) :
    gridPosition (s*r) (s*x) = gridPosition r x := by
  unfold gridPosition
  rw [gridStep_scale s r, ← mul_add, mul_div_mul_left _ _ hs.ne']

theorem encode_scale {s : ℝ} (hs : 0 < s) (r x u : ℝ) :
    encode (s*r) (s*x) u = encode r x u := by
  have hg := gridPosition_scale hs r x
  have hl : leftCode (s*r) (s*x) = leftCode r x := by
    apply Fin.ext
    change min 4094 ⌊gridPosition (s*r) (s*x)⌋₊ = min 4094 ⌊gridPosition r x⌋₊
    rw [hg]
  have hu : rightCode (s*r) (s*x) = rightCode r x := by
    apply Fin.ext
    exact congrArg (fun i : Code => i.val + 1) hl
  have hf : fraction (s*r) (s*x) = fraction r x := by
    simp only [fraction, hg, hl]
  unfold encode
  rw [hf, hu, hl]

theorem quantize_scale {s : ℝ} (hs : 0 < s) (r x u : ℝ) :
    quantize (s*r) (s*x) u = s * quantize r x u := by
  unfold quantize
  rw [encode_scale hs r x u]
  unfold decode
  rw [gridStep_scale s r]
  ring

/-- A fixed hardware half-width gives the same decoded scalar after
positive rescaling of the query row and inverse scaling of its readout. -/
theorem quantize_commonRange {r hardware : ℝ} (hr : 0 < r) (hh : 0 < hardware) (x u : ℝ) :
    quantize hardware ((hardware/r)*x) u / (hardware/r) = quantize r x u := by
  let s := hardware/r
  have hs : 0 < s := div_pos hh hr
  have hwidth : s*r = hardware := div_mul_cancel₀ _ hr.ne'
  have hq := quantize_scale hs r x u
  rw [hwidth] at hq
  change quantize hardware (s*x) u / s = quantize r x u
  rw [hq, mul_div_cancel_left₀ _ hs.ne']

theorem independent_encode {I : Type} [Fintype I] (r x : I → ℝ) :
    iIndepFun (fun i (u : I → ℝ) => encode (r i) (x i) (u i))
      (Measure.pi (fun _ : I => unitNoise)) :=
  iIndepFun_pi (μ := fun _ : I => unitNoise) (X := fun i => encode (r i) (x i))
    (fun i => (encode_at_measurable (r i) (x i)).aemeasurable)

theorem independent_quantize_map {I : Type} [Fintype I] (r x : I → ℝ) (f : ℝ → ℝ) :
    iIndepFun (fun i (u : I → ℝ) => f (quantize (r i) (x i) (u i)))
      (Measure.pi (fun _ : I => unitNoise)) :=
  iIndepFun_pi (μ := fun _ : I => unitNoise)
    (X := fun i u => f (quantize (r i) (x i) u)) (fun i =>
      ((measurable_of_countable (fun a : Code => f (decode (r i) a))).comp
        (encode_at_measurable (r i) (x i))).aemeasurable)

theorem quantize_map_integrable (r x : ℝ) (f : ℝ → ℝ) :
    Integrable (fun u => f (quantize r x u)) unitNoise :=
  integrable_encode r x (fun i => f (decode r i))

theorem quantize_mean {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    (∫ u, quantize r x u ∂unitNoise) = x := by
  have hq : Integrable (quantize r x) unitNoise := quantize_map_integrable r x id
  have h := quantize_unbiased hr hx
  rw [integral_sub hq (integrable_const x), integral_const, probReal_univ, one_smul] at h
  exact sub_eq_zero.mp h

theorem quantize_variance {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    variance (quantize r x) unitNoise ≤ (r/4095)^2 := by
  have hm : Measurable (quantize r x) :=
    (decode_measurable r).comp (encode_at_measurable r x)
  rw [variance_eq_integral hm.aemeasurable, quantize_mean hr hx]
  exact quantize_variance_bound hr hx

theorem quantize_map_variance_eq (r x : ℝ) (f : ℝ → ℝ) :
    (∫ u, (f (quantize r x u) - ∫ v, f (quantize r x v) ∂unitNoise)^2 ∂unitNoise) =
      fraction r x * (1 - fraction r x) *
        (f (decode r (rightCode r x)) - f (decode r (leftCode r x)))^2 := by
  let p := fraction r x
  let right := f (decode r (rightCode r x))
  let left := f (decode r (leftCode r x))
  have hm : (∫ v, f (quantize r x v) ∂unitNoise) = p * right + (1 - p) * left :=
    integral_encode r x (fun i => f (decode r i))
  rw [hm]
  change (∫ u, (fun i => (f (decode r i) - (p * right + (1 - p) * left))^2)
    (encode r x u) ∂unitNoise) = _
  rw [integral_encode r x (fun i => (f (decode r i) - (p*right + (1-p)*left))^2)]
  change p * (right - (p*right + (1-p)*left))^2 + (1-p) *
    (left - (p*right + (1-p)*left))^2 = p * (1-p) * (right-left)^2
  ring

theorem quantize_weight_variance_bound {r x : ℝ} (hr : 0 < r) (f : ℝ → ℝ)
    (hLip : ∀ y z, |f y - f z| ≤ |y-z|) :
    (∫ u, (f (quantize r x u) - ∫ v, f (quantize r x v) ∂unitNoise)^2 ∂unitNoise) ≤
      (r / 4095)^2 := by
  have hs := gridStep_pos hr
  have hdiff :
      |f (decode r (rightCode r x)) - f (decode r (leftCode r x))| ≤ gridStep r := by
    simpa only [adjacent_spacing, abs_of_pos hs] using
      hLip (decode r (rightCode r x)) (decode r (leftCode r x))
  have hf := fraction_mem r x
  have hp : 0 ≤ fraction r x * (1 - fraction r x) := by
    exact mul_nonneg hf.1 (sub_nonneg.mpr hf.2)
  have hq : fraction r x * (1 - fraction r x) ≤ 1/4 := by
    nlinarith [sq_nonneg (fraction r x - 1/2)]
  rw [quantize_map_variance_eq]
  calc
    _ ≤ fraction r x * (1-fraction r x) * gridStep r^2 :=
      mul_le_mul_of_nonneg_left (sq_le_sq.mpr (by simpa only [abs_of_pos hs] using hdiff)) hp
    _ ≤ (1/4) * gridStep r^2 := mul_le_mul_of_nonneg_right hq (sq_nonneg _)
    _ = _ := by unfold gridStep; ring

theorem quantize_weight_bias_bound {r x c g : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r)
    (hc : 0 ≤ c) (f : ℝ → ℝ)
    (hrem : ∀ y ∈ Icc (-r) r, |f y - f x - g*(y-x)| ≤ c*(y-x)^2) :
    |∫ u, (f (quantize r x u) - f x) ∂unitNoise| ≤ c * (r / 4095)^2 := by
  let p := fraction r x
  let left := decode r (leftCode r x)
  let right := decode r (rightCode r x)
  have hp : 0 ≤ p := (fraction_mem r x).1
  have hp' : 0 ≤ 1-p := sub_nonneg.mpr (fraction_mem r x).2
  have hm : p * (right-x) + (1-p) * (left-x) = 0 := by
    dsimp [p, left, right]
    rw [right_error hr hx, left_error hr hx]
    ring
  have he (f : Code → ℝ) := integral_encode r x f
  have hleft := hrem left (decode_inRange hr.le _)
  have hright := hrem right (decode_inRange hr.le _)
  have hmean :
      (∫ u, (f (quantize r x u) - f x) ∂unitNoise) =
        p * (f right - f x - g*(right-x)) + (1-p) * (f left - f x - g*(left-x)) := by
    change (∫ u, (fun i => f (decode r i) - f x) (encode r x u) ∂unitNoise) = _
    rw [he (fun i => f (decode r i) - f x)]
    change p*(f right-f x) + (1-p)*(f left-f x) =
      p * (f right - f x - g*(right-x)) + (1-p) * (f left - f x - g*(left-x))
    linear_combination g*hm
  have hmoment :
      (∫ u, (quantize r x u - x)^2 ∂unitNoise) = p*(right-x)^2 + (1-p)*(left-x)^2 :=
    he (fun i => (decode r i-x)^2)
  rw [hmean]
  calc
    _ ≤ p * |f right - f x - g*(right-x)| + (1-p) * |f left - f x - g*(left-x)| := by
      simpa only [abs_mul, abs_of_nonneg hp, abs_of_nonneg hp'] using abs_add_le
        (p * (f right - f x - g*(right-x))) ((1-p) * (f left - f x - g*(left-x)))
    _ ≤ p * (c*(right-x)^2) + (1-p) * (c*(left-x)^2) :=
      add_le_add (mul_le_mul_of_nonneg_left hright hp) (mul_le_mul_of_nonneg_left hleft hp')
    _ = c * (∫ u, (quantize r x u - x)^2 ∂unitNoise) := by rw [hmoment]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (quantize_variance_bound hr hx) hc


theorem readoutWeight_roundBias {x : ℝ} (hx : x ∈ Icc (-8:ℝ) 8) :
    |∫ u, (readoutWeight (quantize 8 x u) - readoutWeight x) ∂unitNoise| ≤
      0.8 * (8/4095)^2 :=
  quantize_weight_bias_bound (g := readoutWeightDeriv x) (by norm_num) hx (by norm_num)
    readoutWeight (fun y _ => readoutWeight_taylor x y)

theorem readoutWeight_roundVariance (x : ℝ) :
    (∫ u, (readoutWeight (quantize 8 x u) -
      ∫ v, readoutWeight (quantize 8 x v) ∂unitNoise)^2 ∂unitNoise) ≤ (8/4095)^2 :=
  quantize_weight_variance_bound (x := x) (by norm_num) readoutWeight readoutWeight_lipschitz


end

end V8.RealModel.Readout12
