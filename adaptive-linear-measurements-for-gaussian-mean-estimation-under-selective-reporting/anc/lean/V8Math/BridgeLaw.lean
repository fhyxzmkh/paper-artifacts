import V8Math.BridgeLog
import V8Math.RawPairDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def rel (a x : ℝ) := b.c*b.weight a x
def pdf (a x : ℝ) := b.rel a x*phi x
def law (a : ℝ) := standardG.withDensity (fun x => ENNReal.ofReal (b.rel a x))

theorem rel_meas (a : ℝ) : Measurable (b.rel a) := (b.weight_moments a).meas.const_mul _
theorem rel_int (a : ℝ) : Integrable (b.rel a) standardG := (b.weight_moments a).int.const_mul _
theorem pdf_meas (a : ℝ) : Measurable (b.pdf a) := (b.rel_meas _).mul phi_cont.measurable
theorem pdf_int (a : ℝ) : Integrable (b.pdf a) := gaussian_integrable_density (b.rel_int _)
theorem rel_mass (a : ℝ) : (∫ x, b.rel a x ∂standardG) = 1 := by
  unfold rel
  rw [integral_const_mul,(b.weight_moments a).mass]

theorem density_eq (a : ℝ) :
    b.law a = volume.withDensity (fun x => ENNReal.ofReal (b.pdf a x)) := by
  rw [law,standardG,gaussianReal_of_var_ne_zero _ (by norm_num : (1:NNReal) ≠ 0),
    ← withDensity_mul _ (measurable_gaussianPDF _ _) (b.rel_meas a).ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro x
  change gaussianPDF 0 1 x * ENNReal.ofReal (b.rel a x) = ENNReal.ofReal (b.pdf a x)
  rw [gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),pdf,mul_comm]
  rfl

namespace Safe
variable {b} {l a : ℝ} (hs : b.Safe l)
include hs

theorem rel_pos (ha : |a| ≤ 1) (x : ℝ) : 0 < b.rel a x := mul_pos b.cp (hs.positive ha x)
theorem pdf_pos (ha : |a| ≤ 1) (x : ℝ) : 0 < b.pdf a x := mul_pos (hs.rel_pos ha x) (phi_pos x)

theorem prob (ha : |a| ≤ 1) : IsProbabilityMeasure (b.law a) := by
  constructor
  rw [law,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (b.rel_int a)
      (ae_of_all _ fun x => (hs.rel_pos ha x).le),b.rel_mass,ENNReal.ofReal_one]

theorem density (ha : |a| ≤ 1) : ProjectedDensity id (b.law a) volume (b.pdf a) :=
  ⟨b.pdf_meas _,fun x => (hs.pdf_pos ha x).le,by rw [Measure.map_id,b.density_eq]⟩

theorem gaussian (ha : |a| ≤ 1) : ProjectedDensity id (b.law a) standardG (b.rel a) :=
  ⟨b.rel_meas _,fun x => (hs.rel_pos ha x).le,by rw [Measure.map_id,law]⟩

theorem expect (ha : |a| ≤ 1) {f : ℝ → ℝ} (mf : Measurable f) :
    (∫ x, f x ∂b.law a) = b.c * ∫ x, f x*b.weight a x ∂standardG := by
  have he : (∫ x, f x ∂b.law a) = ∫ x, f x*b.rel a x ∂standardG :=
    (hs.gaussian ha).expect measurable_id mf
  rw [he]
  simp_rw [rel,mul_left_comm (f _) b.c,integral_const_mul]

theorem centered (ha : |a| ≤ 1) : (∫ x, x ∂b.law a) = 0 :=
  (hs.expect ha (show Measurable (fun x : ℝ => x) from measurable_id)).trans
    (b.weight_moments a).first

end Safe

end TailBridge

end
end V8.RealModel
