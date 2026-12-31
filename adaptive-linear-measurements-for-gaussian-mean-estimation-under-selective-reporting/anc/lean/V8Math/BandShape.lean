import V8Math.SignControl
import V8Math.SignMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure BandShape (h : ℝ → ℝ) : Prop where
  meas : Measurable h
  bound : ∀ x, |h x| ≤ 1
  zero : (∫ x, h x ∂standardG) = 0

def shapeWeight (ε : ℝ) (h : ℝ → ℝ) (x : ℝ) := 1+ε*h x
def shapeLaw (ε : ℝ) (h : ℝ → ℝ) :=
  standardG.withDensity (fun x => ENNReal.ofReal (shapeWeight ε h x))
def shapeBias (h : ℝ → ℝ) := (∫ x, x*h x ∂standardG)/capBiasUnit

variable {ε : ℝ} {h : ℝ → ℝ}

theorem BandShape.uniform (hh : BandShape h) : UniformBound h := ⟨1,zero_le_one,hh.bound⟩

theorem BandShape.int (hh : BandShape h) : Integrable h standardG :=
  hh.uniform.integrable hh.meas

theorem BandShape.weightMeas (hh : BandShape h) (ε : ℝ) : Measurable (shapeWeight ε h) :=
  (hh.meas.const_mul ε).const_add _

theorem BandShape.range (hh : BandShape h) (he : 0 ≤ ε) (x : ℝ) :
    shapeWeight ε h x ∈ Icc (1-ε) (1+ε) := by
  have hb : |ε*h x| ≤ ε := by
    rw [abs_mul,abs_of_nonneg he]
    exact mul_le_of_le_one_right he (hh.bound x)
  obtain ⟨ha,hb⟩ := abs_le.mp hb
  unfold shapeWeight
  exact ⟨by linarith,by linarith⟩

theorem BandShape.nonneg (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (x : ℝ) :
    0 ≤ shapeWeight ε h x := (sub_nonneg.mpr he.2).trans (hh.range he.1 x).1

theorem BandShape.integral (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (f : ℝ → ℝ) :
    (∫ x, f x ∂shapeLaw ε h) = ∫ x, f x * shapeWeight ε h x ∂standardG := by
  rw [shapeLaw,integral_withDensity_eq_integral_toReal_smul
    (hh.weightMeas ε).ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  exact ae_of_all _ fun x => by dsimp only; rw [ENNReal.toReal_ofReal (hh.nonneg he x),smul_eq_mul,mul_comm]

theorem BandShape.expect (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ}
    (hf : Integrable f standardG) :
    (∫ x, f x ∂shapeLaw ε h) = (∫ x, f x ∂standardG) + ε * ∫ x, f x*h x ∂standardG := by
  rw [hh.integral he,← integral_const_mul,
    ← integral_add hf ((hh.uniform.mul_integrable hh.meas hf).const_mul ε)]
  exact integral_congr_ae (ae_of_all _ fun x => by unfold shapeWeight;ring)

theorem BandShape.prob (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    IsProbabilityMeasure (shapeLaw ε h) := by
  have hi : Integrable (shapeWeight ε h) standardG :=
    (integrable_const _).add (hh.int.const_mul _)
  constructor
  rw [shapeLaw,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (hh.nonneg he))]
  unfold shapeWeight
  rw [integral_add (integrable_const _) (hh.int.const_mul _),integral_const_mul,
    hh.zero,mul_zero,add_zero,integral_const,probReal_univ,one_smul,ENNReal.ofReal_one]

theorem BandShape.mean (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    (∫ x, x ∂shapeLaw ε h) = capBiasUnit*ε*shapeBias h := by
  have hp := biasUnit_pos
  rw [hh.expect he stdInt,integral_id_gaussianReal,zero_add,shapeBias]
  field_simp
  where stdInt : Integrable (fun x => x) standardG := standardG_memLp.integrable (by norm_num)

theorem sign_shape : BandShape signStep := ⟨signStep_meas,signStep_bound,signStep_integral⟩

theorem sign_shape_law (ε : ℝ) : shapeLaw ε signStep = signBase (-ε) := by
  have h : shapeWeight ε signStep = signWeight (-ε) := by
    ext x
    rw [shapeWeight,signWeight]
    ring
  rw [shapeLaw,signBase,h]

end
end V8.RealModel
