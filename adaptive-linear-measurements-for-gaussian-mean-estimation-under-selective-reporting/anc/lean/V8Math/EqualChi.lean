import V8Math.EqualSquare
import V8Math.EqualSeries
import V8Math.CopyDensity
import V8Math.GaussianCenter

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem ProjectedDensity.unit_mass {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P] {f : X → Y} {L : Y → ℝ}
    (hl : ProjectedDensity f P Q L) (mf : Measurable f) : (∫ y, L y ∂Q) = 1 := by
  have h := hl.expect mf (measurable_const (a := (1:ℝ)))
  simpa only [integral_const,probReal_univ,one_smul,one_mul] using h.symm

theorem gaussian_chi_of_second {P : Measure ℝ} [IsProbabilityMeasure P] {L : ℝ → ℝ}
    {d : ℝ} (hl : ProjectedDensity id P standardG L)
    (hp : 0 < 1+d) (he : (∫ y, L y^2 ∂standardG) = 1+d) : GaussianChiSquare P d := by
  have hi : MemLp L 2 standardG :=
    (memLp_two_iff_integrable_sq hl.1.aestronglyMeasurable).mpr
      (Integrable.of_integral_ne_zero (by rw [he];exact hp.ne'))
  have hh := centerAtG_variance hi
  unfold centerAtG at hh
  rw [hl.unit_mass measurable_id,he] at hh
  exact ⟨L,hl.1,hl.2.1,by rw [← hl.2.2,Measure.map_id],
    (show MemLp (fun y => L y-1) 2 standardG from hi.sub (memLp_const _)).integrable_sq,
    by linarith⟩

namespace EqualGroups

def standardized (P : Measure ℝ) := P.map (whiten v₀)
instance standardized_prob (P : Measure ℝ) [IsProbabilityMeasure P] :
    IsProbabilityMeasure (standardized P) := whiten_prob v₀ P

def density (z : ℝ) := likelihood (√v*z)

theorem density_meas : Measurable density :=
  likelihood_meas.comp (measurable_id'.const_mul _)

theorem density_second : (∫ z, density z^2 ∂standardG) = 1+chi :=
  (preserved_integral (standard_scale v₀) (likelihood_meas.pow_const (2:ℕ))).symm.trans
    likelihood_second

theorem chi_pos_mass : 0 < 1+chi := by
  rw [chi,add_sub_cancel]
  exact mul_pos multiplier_pos (by have := Q_pos cutoff;positivity)

theorem standardized_law :
    ProjectedDensity id (standardized positive) standardG density := by
  have h : MeasurePreserving (whiten v₀) (gaussianReal 0 v₀) standardG :=
    ⟨whiten_meas _,whiten_law (show 0 < v₀ from v_pos)⟩
  refine ⟨density_meas,fun _ => likelihood_nonneg _,?_⟩
  rw [Measure.map_id,standardized,positive_law]
  apply map_preserving_density h density_meas
  intro x
  change likelihood (√v*((√v)⁻¹*x)) = likelihood x
  rw [mul_inv_cancel_left₀ (Real.sqrt_pos_of_pos v_pos).ne']

theorem standard_reflect :
    standardized negative = (standardized positive).map (fun x => -x) := by
  rw [standardized,negative,standardized,Measure.map_map (whiten_meas _) measurable_neg,
    Measure.map_map measurable_neg (whiten_meas _)]
  congr 1
  funext x
  simp [whiten]

theorem standardized_chi_plus : GaussianChiSquare (standardized positive) chi := by
  let _ := positive_band.1
  exact gaussian_chi_of_second standardized_law chi_pos_mass density_second

theorem standardized_chi_minus : GaussianChiSquare (standardized negative) chi := by
  let _ := negative_band.1
  have hn : MeasurePreserving (fun x : ℝ => -x) standardG standardG :=
    ⟨measurable_neg,by simp [standardG,gaussianReal_map_neg]⟩
  have hl : ProjectedDensity id (standardized negative) standardG (fun z => density (-z)) := by
    refine ⟨density_meas.comp measurable_neg,fun _ => likelihood_nonneg _,?_⟩
    have h := standardized_law.2.2
    rw [Measure.map_id] at h
    rw [Measure.map_id,standard_reflect,h]
    exact map_preserving_density hn (density_meas.comp measurable_neg) (fun x => by simp)
  exact gaussian_chi_of_second hl chi_pos_mass
    ((preserved_integral hn (density_meas.pow_const (2:ℕ))).symm.trans density_second)

end EqualGroups

end
end V8.RealModel
