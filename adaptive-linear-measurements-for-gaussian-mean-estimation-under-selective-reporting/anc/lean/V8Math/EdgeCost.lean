import V8Math.EdgeRayCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

theorem core_cost :
    Integrable (p.core.indicator (cdfCost p.ν p.law)) ∧
    (∫ y, p.core.indicator (cdfCost p.ν p.law) y) ≤ 1152*p.J/p.B^2 := by
  have hh : 0 ≤ 144*p.J/p.B := div_nonneg (by linarith [p.Jp]) p.bp.le
  have h := p.ray_mass (b := 2) (by norm_num) hh
    (p.K_cost_meas.indicator p.mc) (fun x => by
      by_cases hx : x ∈ p.core
      · rw [indicator_of_mem hx,abs_of_nonneg (p.K_cost_nn x)]
        exact p.K_core hx
      · rw [indicator_of_notMem hx,abs_zero]
        exact mul_nonneg hh (exp_pos _).le)
  exact ⟨h.1,(le_abs_self _).trans (abs_integral_le_integral_abs.trans
    (h.2.trans_eq (by ring)))⟩

theorem split_cost : cdfCost p.ν p.law =
    fun x => p.core.indicator (cdfCost p.ν p.law) x +
    (p.raySet false).indicator (cdfCost p.ν p.law) x +
    (p.raySet true).indicator (cdfCost p.ν p.law) x := by
  funext x
  have hb := p.bp
  simp only [core,indicator,mem_ofPred_eq,abs_le,raySet,Bool.false_eq_true,ite_false,ite_true,
    mem_Iio,mem_Ioi]
  split_ifs <;> grind

theorem K_cost :
    Integrable (cdfCost p.ν p.law) ∧ (∫ y, cdfCost p.ν p.law y) ≤ 1160*p.J/p.B^2 := by
  obtain ⟨ic,hc⟩ := p.core_cost
  obtain ⟨il,hl⟩ := p.ray_cost false
  obtain ⟨ir,hr⟩ := p.ray_cost true
  have ii : Integrable (fun y => p.core.indicator (cdfCost p.ν p.law) y +
    (p.raySet false).indicator (cdfCost p.ν p.law) y) := ic.add il
  rw [p.split_cost]
  refine ⟨ii.add ir,?_⟩
  rw [integral_add ii ir,integral_add ic il]
  apply (add_le_add (add_le_add hc hl) hr).trans
  have ht := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ p.vp.le p.vu 2) p.Jp
  have hb := p.bp
  field_simp
  linarith

def ref := gaussianReal 0 p.ν
def T := transportMap p.ref p.law

theorem displacement_bound : (∫ y, (p.T y-y)^2 ∂p.ref) ≤ 4640*p.J/p.B^2 := by
  have h := p.band.transport_sq (by linarith [p.eu]) p.νp p.K_cost.1
  exact h.trans ((mul_le_mul_of_nonneg_left p.K_cost.2 (by norm_num : (0:ℝ) ≤ 4)).trans_eq
    (by ring))

end Edge

end
end V8.RealModel
