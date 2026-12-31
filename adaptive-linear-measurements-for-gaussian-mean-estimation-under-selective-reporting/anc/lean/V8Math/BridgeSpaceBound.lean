import V8Math.BridgeSplit
import V8Math.DecayTranslation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

variable {b} {l a : ℝ} (hs : b.Safe l)
include hs

theorem Safe.space_cov (ha : |a| ≤ 1) :
    (∫ x, x*b.space a x ∂b.law a) = -1 := by
  let _ := hs.prob ha
  obtain ⟨C,hC⟩ := hs.pdf_decay ha
  have he := (hs.pdf_derivative ha).parts hC
  rw [density_norm (hs.density ha)] at he
  rw [hs.real_expect ha (show Measurable (fun x => x*b.space a x) from measurable_id.mul (b.space_meas a))]
  simp_rw [mul_assoc]
  exact he

theorem Safe.space_info (ha : |a| ≤ 1) :
    (∫ x, b.space a x^2 ∂b.law a) + (∫ x, x^2 ∂b.law a) ≤ 2+b.h^2 := by
  let _ := hs.prob ha
  have i₁ := (hs.space_lp ha).integrable_sq
  have i₂ := hs.power_int ha 2
  have i₃ : Integrable (fun x => x*b.space a x) (b.law a) :=
    (hs.id_lp ha).integrable_mul (hs.space_lp ha)
  have i₄ : Integrable (fun x => b.space a x^2+x^2) (b.law a) := i₁.add i₂
  have h (x : ℝ) : (b.space a x^2+x^2) + 2*(x*b.space a x) ≤ b.h^2 := by
    have hh := pow_le_pow_left₀ (abs_nonneg _) (hs.space_bound ha x) 2
    rw [sq_abs] at hh
    linarith
  have he := integral_mono (i₄.add (i₃.const_mul 2)) (integrable_const _) h
  simp only [Pi.add_apply] at he
  rw [integral_add i₄ (i₃.const_mul _),integral_add i₁ i₂,integral_const_mul,
    hs.space_cov ha,integral_const,probReal_univ,one_smul] at he
  linarith

theorem Safe.space_coarse (ha : |a| ≤ 1) :
    (∫ x, b.space a x^2 ∂b.law a) ≤ 2+b.h^2 :=
  (le_add_of_nonneg_right (integral_nonneg fun _ => sq_nonneg _)).trans (hs.space_info ha)

theorem Safe.variance (ha : |a| ≤ 1) (ht : b.h ≤ b.t) :
    proxyVariance (b.law a) (b.space a) (b.speed a) ≤
      2*(2+b.h^2)*(∫ x, b.speed a x^2 ∂b.law a) := by
  let _ := hs.prob ha
  apply (proxy_variance_le (hs.space_lp ha) (hs.speed_lp ha ht)).trans
  rw [proxySquare,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hs.space_coarse ha) (by norm_num))
    (integral_nonneg fun _ => sq_nonneg _)

end TailBridge

end
end V8.RealModel
