import V8Math.RayKernel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def raySide (right : Bool) (y : ℝ) := if right then Ioi y else Iic y
def halfRay (right : Bool) (a : ℝ) (z : ℝ × ℝ) :=
  (raySide right z.1).indicator (rayKernel a z.1) z.2

variable {a : ℝ}

theorem rayKernel_meas (a y : ℝ) : Measurable (rayKernel a y) := by
  unfold rayKernel
  fun_prop

theorem rayKernel_le (ha : 0 < a) (x y : ℝ) : rayKernel a y x ≤ 1 :=
  exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha.le) (abs_nonneg _))

theorem side_meas (b : Bool) (y : ℝ) : MeasurableSet (raySide b y) := by
  cases b
  · exact measurableSet_Iic
  · exact measurableSet_Ioi

theorem halfRay_meas (b : Bool) (a : ℝ) : Measurable (halfRay b a) := by
  have hm : Measurable (fun z : ℝ × ℝ => rayKernel a z.1 z.2) := by unfold rayKernel;fun_prop
  cases b
  · exact hm.indicator (measurableSet_le measurable_snd measurable_fst)
  · exact hm.indicator (measurableSet_lt measurable_fst measurable_snd)

theorem halfRay_nonneg (b : Bool) (a : ℝ) (z : ℝ × ℝ) : 0 ≤ halfRay b a z :=
  indicator_nonneg (fun _ _ => (exp_pos _).le) _

theorem raySide_mass (ha : 0 < a) (b : Bool) (c : ℝ) :
    (∫ x in raySide b c, rayKernel a c x) = 1/a := by
  have h := exp_pos (a*c)
  cases b
  · have hl : EqOn (rayKernel a c) (fun x => exp (-(a*c))*exp (a*x)) (Iic c) := by
      intro x hx
      dsimp only
      rw [rayKernel,abs_of_nonpos (sub_nonpos.mpr hx),← exp_add]
      congr 1
      ring
    change (∫ x in Iic c, rayKernel a c x) = _
    rw [setIntegral_congr_fun measurableSet_Iic hl,integral_const_mul,integral_exp_mul_Iic ha,exp_neg]
    field_simp
  · have hu : EqOn (rayKernel a c) (fun x => exp (a*c)*exp (-a*x)) (Ioi c) := by
      intro x hx
      dsimp only
      rw [rayKernel,abs_of_nonneg (sub_nonneg.mpr (le_of_lt hx)),← exp_add]
      congr 1
      ring
    change (∫ x in Ioi c, rayKernel a c x) = _
    rw [setIntegral_congr_fun measurableSet_Ioi hu,integral_const_mul,integral_exp_mul_Ioi
      (neg_neg_of_pos ha),neg_mul,exp_neg]
    field_simp

theorem halfRay_column (ha : 0 < a) (b : Bool) (x : ℝ) :
    Integrable (fun y => halfRay b a (y,x)) ∧ (∫ y, halfRay b a (y,x)) = 1/a := by
  have he : (fun y => halfRay b a (y,x)) =ᵐ[volume]
      (raySide (!b) x).indicator (rayKernel a x) := by
    have hn : ∀ᵐ y ∂(volume : Measure ℝ), y ≠ x := by simp [ae_iff]
    filter_upwards [hn] with y hy
    cases b <;> rcases lt_or_gt_of_ne hy with h|h <;>
      simp [halfRay,raySide,indicator,h,h.le,h.not_ge,h.not_gt,rayKernel,abs_sub_comm x y]
  refine ⟨((rayKernel_mass ha x).1.indicator (side_meas _ _)).congr he.symm,?_⟩
  rw [integral_congr_ae he,integral_indicator (side_meas _ _),raySide_mass ha]

end
end V8.RealModel
