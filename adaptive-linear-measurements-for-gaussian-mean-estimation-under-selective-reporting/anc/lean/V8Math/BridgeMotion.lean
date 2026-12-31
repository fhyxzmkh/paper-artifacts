import V8Math.BridgeExponential
import V8Math.DecayGaussian
import V8Math.DecayMotion

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace TailBridge
variable (b : TailBridge)

def flow (a x : ℝ) := b.c*b.change a x*phi x
def score (a x : ℝ) := b.change a x/b.weight a x

theorem flow_meas (a : ℝ) : Measurable (b.flow a) :=
  ((b.change_moments a).meas.const_mul _).mul phi_cont.measurable

theorem score_meas (a : ℝ) : Measurable (b.score a) :=
  (b.change_moments a).meas.div (b.weight_moments a).meas

theorem flow_int (a : ℝ) : Integrable (b.flow a) :=
  gaussian_integrable_density ((b.change_moments a).int.const_mul _)

theorem flow_deriv (x a : ℝ) :
    HasDerivAt (fun u => b.pdf u x) (b.flow a x) a :=
  ((b.weight_deriv a x).const_mul b.c).mul_const _

theorem uniform_flow : ∃ K, ∀ a, |a| ≤ 2 → DecayBound K (b.flow a) := by
  obtain ⟨C,hC,hc⟩ := b.uniform_pair
  refine ⟨expBudget (b.c*C) (2*b.h+1),?_⟩
  intro a ha x
  rw [flow,abs_mul,abs_mul,abs_of_pos b.cp,abs_of_pos (phi_pos _)]
  apply le_trans _ (expBudget_bound (mul_nonneg b.cp.le hC) x)
  rw [mul_assoc b.c C]
  apply mul_le_mul_of_nonneg_right _ (phi_pos _).le
  exact mul_le_mul_of_nonneg_left ((le_add_of_nonneg_left (abs_nonneg _)).trans (hc a ha x))
    b.cp.le

theorem field {a : ℝ} (ha : |a| ≤ 1) : PathField a b.pdf (b.flow a) volume := by
  obtain ⟨K,hK⟩ := b.uniform_flow
  exact motion_field ha b.pdf_meas (b.flow_meas _) b.flow_deriv (b.pdf_int _) hK

variable {b} {l a : ℝ}

theorem Safe.flow_eq (hs : b.Safe l) (ha : |a| ≤ 1) (x : ℝ) :
    b.score a x*b.pdf a x = b.flow a x := by
  have hw := hs.positive ha x
  unfold score pdf rel flow
  field_simp

theorem Safe.motion (hs : b.Safe l) (ha : |a| ≤ 1) :
    PathField a b.pdf (fun x => b.score a x*b.pdf a x) volume := by
  simp_rw [hs.flow_eq ha]
  exact b.field ha

theorem Safe.mean_score (hs : b.Safe l) (ha : |a| ≤ 1) :
    (∫ x, b.score a x ∂b.law a) = 0 := by
  have e (x) : b.score a x*b.weight a x = b.change a x :=
    div_mul_cancel₀ _ (hs.positive ha x).ne'
  rw [hs.expect ha (b.score_meas _)]
  simp_rw [e]
  exact (b.change_moments a).mass

end TailBridge

end
end V8.RealModel
