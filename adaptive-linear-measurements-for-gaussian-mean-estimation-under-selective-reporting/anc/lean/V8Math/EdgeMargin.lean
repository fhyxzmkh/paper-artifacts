import V8Math.EdgeRatio

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

variable {y : ℝ}

theorem core_error (hy : |y| ≤ p.B) :
    |p.ell y-p.quad (p.h*y)| ≤ 2*p.h^2 := by
  have hv := p.vp
  have hh : p.ell y-p.quad (p.h*y) =
      -log p.v/2+p.h^2/2 - p.d*y^2*p.d/(2*p.v) := by
    rw [ell,quad,mul_pow,← mul_assoc p.ξ,← d]
    have e : p.d = 1-p.v := by rw [v];ring
    rw [e]
    field_simp
    ring
  have hl : p.d*y^2 ≤ 1 := by
    have hs : y^2 ≤ p.B^2 := sq_le_sq.mpr (hy.trans (le_abs_self _))
    exact (mul_le_mul_of_nonneg_left hs p.dp.le).trans (by linarith [p.db,p.au])
  have ht : p.d*y^2*p.d/(2*p.v) ≤ p.d := by
    rw [div_le_iff₀ (by positivity),mul_comm p.d (2*p.v)]
    exact mul_le_mul_of_nonneg_right (by linarith [p.vl]) p.dp.le
  have hd := p.dp
  have hn : 0 ≤ p.d*y^2*p.d/(2*p.v) := by positivity
  rw [hh,abs_le]
  constructor <;> linarith [p.logv.1,p.logv.2,p.dh]

theorem log_margin (hy : |y| ≤ p.B) :
    log (1-p.ε)+2*p.t ≤ p.ell y ∧ p.ell y ≤ log (1+p.ε)-2*p.t := by
  have hs : |p.h*y| ≤ p.a-8*p.t := by
    rw [← p.hb,abs_mul,abs_of_pos p.hp]
    exact mul_le_mul_of_nonneg_left hy p.hp.le
  obtain ⟨hl,hu⟩ := abs_le.mp hs
  obtain ⟨hm,hp⟩ := abs_le.mp (p.core_error hy)
  have h1 := p.quad_slope (show -p.a ≤ p.h*y by linarith [p.tp])
    (show p.h*y ≤ p.a by linarith [p.tp])
  have h2 := p.quad_slope (le_refl (-p.a)) (show -p.a ≤ p.h*y by linarith [p.tp])
  rw [p.quad_edges.1] at h1
  rw [p.quad_edges.2] at h2
  constructor <;> linarith [p.ht,p.tp]

theorem scaled_inside (hy : |y| ≤ p.B) {c : ℝ} (hc : |c-1| ≤ p.t) :
    c*p.g y ∈ Icc ((1-p.ε)*p.base y) ((1+p.ε)*p.base y) := by
  obtain ⟨hl,hu⟩ := abs_le.mp hc
  have hp : 0 < c := by linarith [p.tu]
  have ht := log_le_sub_one_of_pos (inv_pos.mpr hp)
  rw [log_inv] at ht
  have hi : c⁻¹ ≤ 1+2*p.t := by
    rw [inv_le_iff_one_le_mul₀ hp]
    nlinarith [p.tu,p.tp]
  have h := p.log_margin hy
  have h1 : 0 < 1-p.ε := by linarith [p.eu]
  have h2 : 0 < 1+p.ε := by linarith [p.ep]
  constructor
  · rw [← log_le_log_iff (mul_pos h1 (p.basep _)) (mul_pos hp (p.gp _)),
      log_mul h1.ne' (p.basep _).ne',log_mul hp.ne' (p.gp _).ne']
    linarith [h.1,p.ratio y]
  · rw [← log_le_log_iff (mul_pos hp (p.gp _)) (mul_pos h2 (p.basep _)),
      log_mul h2.ne' (p.basep _).ne',log_mul hp.ne' (p.gp _).ne']
    linarith [h.2,p.ratio y,log_le_sub_one_of_pos hp,p.tp]

end Edge

end
end V8.RealModel
