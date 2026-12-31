import V8Math.GaussianRows
import Mathlib.Probability.Moments.ComplexMGF

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι : Type} [Fintype ι]

/-- Entire one-dimensional Laplace transforms along all real vectors
    determine a finite measure on the product, with no density condition. -/
theorem row_laplace_unique {P Q : Measure (ι → ℝ)} [IsFiniteMeasure P] [IsFiniteMeasure Q]
    (hP : ∀ w : ι → ℝ, ∀ t : ℝ, Integrable (fun y => Real.exp (t*rowRead w y)) P)
    (he : ∀ w : ι → ℝ, mgf (rowRead w) P = mgf (rowRead w) Q) : P = Q := by
  have hmass : P.real univ = Q.real univ := by
    simpa [mgf] using congrFun (he 0) 0
  have heq := (ENNReal.toReal_eq_toReal_iff' (measure_ne_top P univ)
    (measure_ne_top Q univ)).mp hmass
  have h0 : P = 0 ↔ Q = 0 := by
    rw [← Measure.measure_univ_eq_zero,← Measure.measure_univ_eq_zero,heq]
  have h : MeasurableEmbedding (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (MeasurableEquiv.toLp 2 (ι → ℝ)).measurableEmbedding
  apply h.map_injective
  apply Measure.ext_of_charFun
  funext w
  have ht : integrableExpSet (rowRead w.ofLp) P = Set.univ :=
    Set.eq_univ_of_forall fun t => hP _ t
  have hc := eqOn_complexMGF_of_mgf' (he w.ofLp) h0
    (x := Complex.I) (by simp [ht])
  rw [charFun_pi_real,charFun_pi_real]
  simpa only [complexMGF,mul_comm Complex.I] using hc

/-- The test exponential belongs to L² in every direction and dimension. -/
theorem rowExp_lp (w : ι → ℝ) (t : ℝ) :
    MemLp (fun y => Real.exp (t * rowRead w y)) 2 (gaussianRows ι) := by
  have hm : Measurable (rowRead w) := by
    apply Finset.measurable_sum
    intro i _
    exact (measurable_pi_apply i).const_mul _
  apply (memLp_two_iff_integrable_sq (hm.const_mul t).exp.aestronglyMeasurable).mpr
  have e (y : ι → ℝ) :
      Real.exp (t*rowRead w y)^2 = ∏ i, Real.exp ((2*t*w i)*y i) := by
    rw [sq,← Real.exp_add,← Real.exp_sum,← two_mul,← mul_assoc,rowRead,Finset.mul_sum]
    simp only [mul_assoc]
  simp_rw [e]
  exact Integrable.fintype_prod (f := fun i y => Real.exp ((2*t*w i)*y))
    (μ := fun _ : ι => standardG) fun _ => integrable_exp_mul_gaussianReal _

def weightedRows (f : (ι → ℝ) → ℝ) :=
  (gaussianRows ι).withDensity (fun y => ENNReal.ofReal (f y))

theorem weightedRows_finite {f : (ι → ℝ) → ℝ} (hf : MemLp f 2 (gaussianRows ι))
    (h0 : ∀ y, 0 ≤ f y) : IsFiniteMeasure (weightedRows f) := by
  apply isFiniteMeasure_withDensity
  rw [← ofReal_integral_eq_lintegral_ofReal (hf.integrable (by norm_num)) (ae_of_all _ h0)]
  exact ENNReal.ofReal_ne_top

theorem weightedRows_exp {f : (ι → ℝ) → ℝ} (mf : Measurable f)
    (hf : MemLp f 2 (gaussianRows ι)) (h0 : ∀ y, 0 ≤ f y) (w : ι → ℝ) (t : ℝ) :
    Integrable (fun y => Real.exp (t*rowRead w y)) (weightedRows f) := by
  have h : ∀ᵐ y ∂gaussianRows ι, ENNReal.ofReal (f y) < ⊤ := ae_of_all _ fun _ => ENNReal.ofReal_lt_top
  rw [weightedRows,integrable_withDensity_iff mf.ennreal_ofReal h]
  have e (y) : (ENNReal.ofReal (f y)).toReal = f y := ENNReal.toReal_ofReal (h0 _)
  simp_rw [e]
  exact (rowExp_lp w t).integrable_mul hf

theorem weightedRows_mgf {f : (ι → ℝ) → ℝ} (mf : Measurable f)
    (h0 : ∀ y, 0 ≤ f y) (w : ι → ℝ) (t : ℝ) :
    mgf (rowRead w) (weightedRows f) t =
      ∫ y, f y * Real.exp (t * rowRead w y) ∂gaussianRows ι := by
  rw [mgf,weightedRows,integral_withDensity_eq_integral_toReal_smul
    mf.ennreal_ofReal (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  have e (y) : (ENNReal.ofReal (f y)).toReal = f y := ENNReal.toReal_ofReal (h0 _)
  simp_rw [e,smul_eq_mul]

end
end V8.RealModel
