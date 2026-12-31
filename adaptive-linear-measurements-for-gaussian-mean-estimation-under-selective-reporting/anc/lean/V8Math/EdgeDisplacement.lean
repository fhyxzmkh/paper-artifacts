import V8Math.EdgeCenter

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

theorem energy_bound : p.β^2+(∫ x, p.Δ x^2 ∂p.ref) ≤
    2^43*p.ε^2*phi p.B/p.B^7 := by
  rw [p.centered_energy]
  apply p.displacement_bound.trans
  have hb := p.bp
  apply (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left p.J_bound (by norm_num : (0:ℝ) ≤ 4640)) (sq_nonneg p.B)).trans
  have hh := mul_nonneg (sq_nonneg p.ε) (phi_pos p.B).le
  field_simp
  linarith

theorem β_bound : |p.β| ≤ p.ε := by
  have hh := (le_add_of_nonneg_right (integral_nonneg
    (μ := p.ref) (f := fun x => p.Δ x^2) (fun _ => sq_nonneg _))).trans p.energy_bound
  have ht : phi p.B ≤ 1 := by
    have hp := p.bp
    rw [phi_eq]
    have hu : (√(2*π))⁻¹ ≤ 1 := show stdPeak ≤ 1 by linarith [peak_interval.2]
    exact (mul_le_of_le_one_left (exp_pos _).le hu).trans (exp_le_one_iff.mpr (by nlinarith))
  have hl : 2^43*phi p.B ≤ p.B^7 := by
    linarith [pow_le_pow_left₀ (by norm_num) p.big 7]
  apply le_of_sq_le_sq _ p.ep.le
  rw [sq_abs]
  apply hh.trans
  rw [div_le_iff₀ (pow_pos p.bp _)]
  linarith [mul_le_mul_of_nonneg_left hl (sq_nonneg p.ε)]

theorem hε : p.h ≤ p.ε := by nlinarith [p.ha,p.ae,p.big,p.hp]

theorem scale_bound : |(√p.v)⁻¹ - 1| ≤ p.ε := by
  have hs := sqrt_pos.mpr p.vp
  have hu : √p.v ≤ 1 := Real.sqrt_le_one.mpr p.vu
  have hv : p.v ≤ √p.v := by nlinarith [sq_sqrt p.vp.le]
  have hd : 2*p.d ≤ p.ε := by nlinarith [p.hu,p.hp,p.hε,p.dh]
  have hi : p.v⁻¹ ≤ 1+2*p.d := by
    rw [inv_le_iff_one_le_mul₀ p.vp,v]
    nlinarith [p.dt,p.tu,p.dp]
  rw [abs_le]
  constructor
  · linarith [(one_le_inv₀ hs).mpr hu,p.ep]
  · linarith [one_div_le_one_div_of_le p.vp hv,show 1/p.v = p.v⁻¹ by rw [one_div],
      show 1/√p.v = (√p.v)⁻¹ by rw [one_div]]

theorem point_bound (y : ℝ) : |p.Δ y| ≤ 6*p.ε+p.ε*|y| := by
  have ht : |p.T y-p.h-y/√p.v| ≤ 4*p.ε :=
    p.band.transport_distance ⟨p.ep.le,p.eu⟩ p.νp y
  have hu : |y/√p.v-y| ≤ p.ε*|y| := by
    rw [show y/√p.v-y = ((√p.v)⁻¹-1)*y by ring,abs_mul]
    exact mul_le_mul_of_nonneg_right p.scale_bound (abs_nonneg _)
  unfold Δ D
  rw [abs_le]
  obtain ⟨a,b⟩ := abs_le.mp ht
  obtain ⟨c,d⟩ := abs_le.mp hu
  obtain ⟨e,f⟩ := abs_le.mp p.β_bound
  constructor <;> linarith [p.hε,p.hp]

end Edge

end
end V8.RealModel
