import V8Math.EdgeEntropy
import V8Math.WitnessKL

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

open InformationTheory

def logAgainst (b y : ℝ) := log (p.f y / gaussianPDFReal b p.ν y)

theorem against_eq (b y : ℝ) :
    p.logAgainst b y = p.logR y - b/p.v*y + b^2/(2*p.v) := by
  have hh := gaussianPDFReal_pos b p.ν y p.νp.ne'
  have hv := p.vp
  rw [logAgainst,logR,log_div (p.fp _).ne' hh.ne',log_div (p.fp _).ne' (p.gp _).ne',g]
  simp only [gaussianPDFReal_def,sub_zero,show (p.ν:ℝ) = p.v from rfl]
  have ht : 0 < (√(2*π*p.v))⁻¹ := by positivity
  rw [log_mul ht.ne' (exp_pos _).ne',log_mul ht.ne' (exp_pos _).ne',log_exp,log_exp]
  field_simp
  ring

theorem against_int (b : ℝ) : Integrable (p.logAgainst b) p.law := by
  let _ := p.law_prob
  have h : p.logAgainst b = fun y => p.logR y - b/p.v*y + b^2/(2*p.v) := funext (p.against_eq b)
  rw [h]
  exact (p.logR_int.sub (p.id_int.const_mul _)).add (integrable_const _)

theorem against_KL (b : ℝ) : klDiv p.law (gaussianReal b p.ν) =
    ENNReal.ofReal (∫ x, p.logAgainst b x ∂p.law) := by
  let _ := p.law_prob
  have he := p.density_ratio (μ := b) p.νp
  have ha : p.law ≪ gaussianReal b p.ν := by rw [he];exact withDensity_absolutelyContinuous _ _
  have hm : Measurable (fun y => p.f y / gaussianPDFReal b p.ν y) :=
    p.fm.div (measurable_gaussianPDFReal b p.ν)
  have hh : llr p.law (gaussianReal b p.ν) =ᵐ[p.law] p.logAgainst b := by
    apply ha.ae_le
    rw [he]
    filter_upwards [Measure.rnDeriv_withDensity (gaussianReal b p.ν) hm.ennreal_ofReal] with x hx
    rw [llr,hx,ENNReal.toReal_ofReal (div_nonneg (p.fp _).le (gaussianPDFReal_nonneg _ _ _))]
    rfl
  rw [klDiv_of_ac_of_integrable ha ((p.against_int b).congr hh.symm),integral_congr_ae hh,
    probReal_univ,probReal_univ,add_sub_cancel_right]

theorem center_KL :
    klDiv p.X (gaussianReal 0 p.ν) =
    ENNReal.ofReal ((∫ x, p.logR x ∂p.law)-p.β^2/(2*p.v)) := by
  let _ := p.law_prob
  let _ := p.X_band.1
  have he : (∫ x, p.logAgainst p.β x ∂p.law) = (∫ x, p.logR x ∂p.law)-p.β^2/(2*p.v) := by
    simp_rw [p.against_eq]
    have hi : Integrable (fun x => p.logR x - p.β/p.v*x) p.law :=
      p.logR_int.sub (p.id_int.const_mul _)
    rw [integral_add hi (integrable_const _),
      integral_sub p.logR_int (p.id_int.const_mul _),integral_const_mul,integral_const,
      probReal_univ,one_smul]
    change _ - p.β/p.v*p.β + _ = _
    ring
  rw [← he,← p.against_KL]
  apply le_antisymm
  · have h := klDiv_map_le p.law (gaussianReal p.β p.ν) (measurable_id'.add_const (-p.β))
    rw [gaussianReal_map_add_const,add_neg_cancel] at h
    exact h
  · have h := klDiv_map_le p.X (gaussianReal 0 p.ν) (measurable_id'.add_const p.β)
    rw [X,Measure.map_map (measurable_id'.add_const _) (measurable_id'.add_const _),
      show (fun x => x+p.β) ∘ (fun x => x + -p.β) = id by funext x;simp,
      Measure.map_id,gaussianReal_map_add_const,zero_add] at h
    exact h

theorem sharp_KL : klDiv p.X (gaussianReal 0 p.ν) ≤
    ENNReal.ofReal (5*2^30*p.ε^2*phi p.B/p.B^5) := by
  rw [p.center_KL]
  apply ENNReal.ofReal_le_ofReal
  have hv := p.vp
  refine (sub_le_self _ (by positivity)).trans (p.logR_bound.trans ?_)
  exact (mul_le_mul_of_nonneg_left p.J_bound (by norm_num : (0:ℝ) ≤ 5)).trans_eq (by ring)

end Edge

end
end V8.RealModel
