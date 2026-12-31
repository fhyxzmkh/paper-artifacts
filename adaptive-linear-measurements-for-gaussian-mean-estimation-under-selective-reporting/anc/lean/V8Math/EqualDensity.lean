import V8Math.EqualSites
import V8Math.AffineTail
import V8Math.RankEntropy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem map_preserving_density {P Q : Measure ℝ} {T f g : ℝ → ℝ}
    (ht : MeasurePreserving T P Q) (mg : Measurable g) (he : ∀ x, g (T x) = f x) :
    (P.withDensity (fun x => ENNReal.ofReal (f x))).map T =
      Q.withDensity (fun x => ENNReal.ofReal (g x)) := by
  ext s hs
  rw [Measure.map_apply ht.measurable hs,withDensity_apply _ (ht.measurable hs),
    withDensity_apply _ hs,← (ht.restrict_preimage hs).lintegral_comp mg.ennreal_ofReal]
  simp only [he]

namespace EqualGroups

def v₀ : NNReal := ⟨v,v_pos.le⟩
def v₁ : NNReal := ⟨v/w,(div_pos v_pos w_pos).le⟩
def tiltedMean := 2*u*v/w
def step (y : ℝ) := signWeight (1/2) (y-u)
def ratio (y : ℝ) := √v * Real.exp (y^2/(2*v)-(y-u)^2/2)
def likelihood (y : ℝ) := ratio y * step y
abbrev positive := signSignal (1/2)
abbrev negative := positive.map (fun y => -y)

theorem positive_band : InBand u (1/2) positive := by
  rw [u_eq]
  exact signSignal_inBand (by norm_num) (by norm_num)

theorem negative_band : InBand (-u) (1/2) negative := positive_band.reflect

theorem step_meas : Measurable step := (signWeight_meas _).comp (measurable_id'.sub_const _)

theorem step_law :
    positive = (gaussianReal u 1).withDensity (fun y => ENNReal.ofReal (step y)) := by
  have ht : MeasurePreserving (fun y => y+u) standardG (gaussianReal u 1) :=
    ⟨by fun_prop,by rw [standardG,gaussianReal_map_add_const,zero_add]⟩
  rw [positive,signSignal,← u_eq,signBase]
  exact map_preserving_density ht step_meas (by intro x;simp [step])

theorem likelihood_meas : Measurable likelihood := by
  have h : Measurable ratio := by unfold ratio;fun_prop
  exact h.mul step_meas

theorem likelihood_nonneg (y : ℝ) : 0 ≤ likelihood y :=
  mul_nonneg (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)
    (signWeight_nonneg (by norm_num : |(1/2:ℝ)| ≤ 1) (y-u))

theorem ratio_formula (y : ℝ) :
    gaussianPDFReal 0 v₀ y * ratio y = gaussianPDFReal u 1 y := by
  have hh := Real.sqrt_pos_of_pos v_pos
  simp only [gaussianPDFReal_def,ratio,show (v₀:ℝ) = v from rfl,NNReal.coe_one,
    mul_one,sub_zero,Real.sqrt_mul (by positivity : 0 ≤ 2*π)]
  rw [mul_mul_mul_comm,← Real.exp_add,show -y^2/(2*v)+(y^2/(2*v)-(y-u)^2/2) =
    -(y-u)^2/2 by ring,mul_inv]
  field_simp

theorem positive_law :
    positive = (gaussianReal 0 v₀).withDensity (fun y => ENNReal.ofReal (likelihood y)) := by
  have hv : v₀ ≠ 0 := (show 0 < v₀ from v_pos).ne'
  rw [step_law,gaussianReal_of_var_ne_zero _ one_ne_zero,gaussianReal_of_var_ne_zero _ hv,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) step_meas.ennreal_ofReal,
    ← withDensity_mul _ (measurable_gaussianPDF _ _) likelihood_meas.ennreal_ofReal]
  apply withDensity_congr_ae
  apply ae_of_all
  intro y
  simp only [Pi.mul_apply,gaussianPDF,← ENNReal.ofReal_mul (gaussianPDFReal_nonneg _ _ _),
    likelihood,← mul_assoc,ratio_formula]

end EqualGroups

end
end V8.RealModel
