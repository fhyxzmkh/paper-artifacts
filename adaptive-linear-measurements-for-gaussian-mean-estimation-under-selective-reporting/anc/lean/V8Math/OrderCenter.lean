import V8Math.OrderHarmonic
import V8Math.CopiesFourth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

open scoped ProbabilityTheory

def surprise (i : Fin n) (y : Reports n) := T (order i y)

theorem surprise_meas (i : Fin n) : Measurable (surprise i) :=
  T_meas.comp (order_meas i)

theorem surprise_lp (i : Fin (n+1)) : FourthLp (surprise i) (uniformSample (n+1)) := by
  have hm := surprise_meas i
  refine ⟨(memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr (order_moment i 2).1,
    (memLp_two_iff_integrable_sq (hm.pow_const (2:ℕ)).aestronglyMeasurable).mpr ?_⟩
  simp_rw [← pow_mul]
  exact (order_moment i 4).1

theorem surprise_moment (i : Fin (n+1)) (p : ℕ) :
    (∫ y, surprise i y^p ∂uniformSample (n+1)) = moment n i.val p :=
  (order_moment i p).2

theorem surprise_mean (i : Fin (n+1)) :
    (∫ y, surprise i y ∂uniformSample (n+1)) = moment n i.val 1 := by
  simpa using surprise_moment i 1

theorem log_stats (i : Fin (n+1)) :
    (∫ y, log (order i y) ∂uniformSample (n+1)) = -harmonic n i.val 1 ∧
    Var[fun y => log (order i y); uniformSample (n+1)] = harmonic n i.val 2 := by
  have e : (fun y => log (order i y)) = -surprise i := by ext; simp [surprise,T]
  rw [e,variance_neg,variance_eq_sub (surprise_lp i).second]
  have hh : integral (uniformSample (n+1)) (-surprise i) = -∫ y, surprise i y ∂uniformSample (n+1) :=
    integral_neg _
  simp only [hh,Pi.pow_apply,surprise_mean,surprise_moment,
    ← harmonic_mean i.isLt.le,← harmonic_spread i.isLt.le,spread,true_and]

theorem central_formula {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : FourthLp f P) (v : ℝ) :
    (∫ x, (f x-v)^4 ∂P) = (∫ x, f x^4 ∂P) - (4*v)*(∫ x, f x^3 ∂P)
    + (6*v^2)*(∫ x, f x^2 ∂P) - (4*v^3)*(∫ x, f x ∂P) + v^4 := by
  have h (x : Ω) : (f x-v)^4 = f x^4 - (4*v)*f x^3 + (6*v^2)*f x^2 -
      (4*v^3)*f x + v^4 := by ring
  have i1 := hf.integrable.const_mul (4*v^3)
  have i2 := hf.second.integrable_sq.const_mul (6*v^2)
  have i3 := hf.int_cube.const_mul (4*v)
  have h1 : Integrable (fun x => f x^4 - (4*v)*f x^3) P := hf.int_four.sub i3
  have h2 : Integrable (fun x => f x^4 - (4*v)*f x^3 + (6*v^2)*f x^2) P := h1.add i2
  have h3 : Integrable (fun x => f x^4 - (4*v)*f x^3 + (6*v^2)*f x^2 - (4*v^3)*f x) P :=
    h2.sub i1
  simp_rw [h]
  rw [integral_add h3 (integrable_const _),integral_sub h2 i1,integral_add h1 i2,
    integral_sub hf.int_four i3,integral_const_mul,integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul]

theorem surprise_centered (i : Fin (n+1)) :
    (∫ y, (surprise i y-moment n i.val 1)^4 ∂uniformSample (n+1)) = fourth n i.val := by
  rw [central_formula (surprise_lp i),surprise_moment,surprise_moment,surprise_moment,
    surprise_mean,fourth]
  ring

end Ranks

end
end V8.RealModel
