import V8Math.MovingSecond

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def firstRate (last : Bool) :=
  if last then capBiasUnit else capBiasUnit+2*0.238*(2*capBiasUnit+0.29)

theorem firstRate_pos (last : Bool) : 0 ≤ firstRate last := by
  have h := biasUnit_pos
  unfold firstRate
  split <;> positivity

theorem firstRate_sum : 4*firstRate false+2*firstRate true < 8.4 := by
  have hb : capBiasUnit ≤ 0.798 := by nlinarith [biasUnit_bounds.2.1]
  simp only [firstRate,Bool.false_eq_true,ite_true,ite_false]
  linarith only [hb]

theorem expectation_variation {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {f g v : Ω → ℝ} (hf : Integrable f P) (hg : Integrable g P) (hv : Integrable v P)
    (h : ∀ x, |f x-g x| ≤ v x) :
    |(∫ x, f x ∂P)-(∫ x, g x ∂P)| ≤ ∫ x, v x ∂P := by
  rw [← integral_sub hf hg,← Real.norm_eq_abs]
  exact (norm_integral_le_integral_norm _).trans (integral_mono (hf.sub' hg).norm hv h)

variable {P Q R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    [IsProbabilityMeasure R] {t : ℝ}

theorem jumpFirst_int (hr : DensityCeiling R standardG (1.01^2)) (ht : |t| ≤ 0.021) :
    Integrable (fun x => jumpFirst (x-√2*t)) R :=
  (integrable_const _).add ((spare_norm hr ht).lp.integrable (by norm_num)).abs

theorem jumpSecond_int (hr : DensityCeiling R standardG (1.01^2)) (ht : |t| ≤ 0.021) :
    Integrable (fun x => jumpSecond (x-√2*t)) R := by
  have hi : MemLp (fun x => |spareValue t x|) 2 R := (spare_norm hr ht).lp.norm
  exact (integrable_const _).add ((memLp_const capBiasUnit).add hi).integrable_sq

theorem moveT_average (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (hr : DensityCeiling R standardG (1.01^2))
    (ht : |t| ≤ 0.021) (last : Bool) (x : ℝ) :
    |(∫ p, moveT last t x p ∂otherLaw P Q R) - (∫ p, moveT last t 0 p ∂otherLaw P Q R)| ≤
      firstRate last * |x| := by
  have hi := (moveT_lp hp hq hr last t x).integrable (by norm_num)
  have hj := (moveT_lp hp hq hr last t 0).integrable (by norm_num)
  cases last
  · have hk := (crossingNumber_int (P := P) (Q := Q) t x).mul_prod (jumpFirst_int hr ht)
    have hm : Integrable (fun p => capBiasUnit*|x| +
        crossingNumber t x p.1*jumpFirst (p.2-√2*t)) (otherLaw P Q R) :=
      (integrable_const _).add hk
    apply (expectation_variation hi hj hm (moveT_first t x)).trans
    rw [integral_add (integrable_const _) hk,integral_const,probReal_univ,one_smul,
      integral_prod_mul (crossingNumber t x) (fun z => jumpFirst (z-√2*t))]
    have hn : 0 ≤ ∫ z, jumpFirst (z-√2*t) ∂R :=
      integral_nonneg fun z => add_nonneg (mul_nonneg (by norm_num) biasUnit_pos.le) (abs_nonneg _)
    have hb := mul_le_mul (crossingNumber_mean hp hq t x) (jumpFirst_mean hr ht) hn (by positivity)
    simp only [firstRate,Bool.false_eq_true,ite_false]
    linarith only [hb]
  · apply (expectation_variation hi hj (integrable_const _) (moveT_last_first t x)).trans
    rw [integral_const,probReal_univ,one_smul]
    exact le_rfl

theorem jumpSecond_mass (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG (1.01^2)) (hr : DensityCeiling R standardG (1.01^2))
    (ht : |t| ≤ 0.021) (x : ℝ) :
    (∫ p, crossingNumber t x p.1*jumpSecond (p.2-√2*t) ∂otherLaw P Q R) ≤
      2*0.238*|x| * (capBiasUnit^2+(capBiasUnit+0.29)^2) := by
  rw [integral_prod_mul (crossingNumber t x) (fun z => jumpSecond (z-√2*t))]
  exact mul_le_mul (crossingNumber_mean hp hq t x) (jumpSecond_mean hr ht)
    (integral_nonneg (fun _ => add_nonneg (sq_nonneg _) (sq_nonneg _))) (by positivity)

end
end V8.RealModel
