import V8Math.EdgeFarMoment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Edge

variable (p : Edge)

open InformationTheory

theorem cost_nn (x : ℝ) : 0 ≤ p.cost x := by unfold cost;positivity

theorem cost_dom (x : ℝ) : p.cost x ≤ 5*p.Δ x^2 + p.extra x := by
  unfold cost extra
  split
  · rename_i h
    have hs := sq_le_sq.mpr (h.trans (le_abs_self _))
    have hu : x^2/p.B^2 ≤ 4 := (div_le_iff₀ (pow_pos p.bp _)).mpr (by linarith)
    linarith [mul_le_mul_of_nonneg_left hu (sq_nonneg (p.Δ x))]
  · linarith [sq_nonneg (p.Δ x)]

theorem cost_int : Integrable p.cost p.ref := by
  have hi := (p.Δ_lp.integrable_sq.const_mul (5:ℝ)).add p.extra_moment.1
  have hm : Measurable p.cost := by
    have h := p.Δ_cont.measurable
    unfold cost
    fun_prop
  exact hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun x =>
    (Real.norm_of_nonneg (p.cost_nn x)).le.trans (p.cost_dom x))

theorem cost_integral : (∫ x, p.cost x ∂p.ref) ≤
    5*(∫ x, p.Δ x^2 ∂p.ref) + 768*p.ε^2*p.B*phi (2*p.B) := by
  have hi : Integrable (fun x => 5*p.Δ x^2+p.extra x) p.ref :=
    (p.Δ_lp.integrable_sq.const_mul (5:ℝ)).add p.extra_moment.1
  have he := integral_mono p.cost_int hi p.cost_dom
  rw [integral_add (p.Δ_lp.integrable_sq.const_mul _) p.extra_moment.1,
    integral_const_mul] at he
  exact he.trans (add_le_add (le_refl _) p.extra_moment.2)

theorem extra_negligible : 768*p.ε^2*p.B*phi (2*p.B) ≤
    768*p.ε^2*phi p.B/p.B^8 := by
  rw [le_div_iff₀ (pow_pos p.bp _)]
  linarith [mul_le_mul_of_nonneg_left p.far_vanish (show 0 ≤ 768*p.ε^2 by positivity)]

theorem sharp_cost : p.β^2+(∫ x, p.cost x ∂p.ref) ≤ 2^46*p.ε^2*phi p.B/p.B^7 := by
  let M := p.ε^2*phi p.B/p.B^7
  have hb := p.bp
  have hu : 0 ≤ M := div_nonneg (mul_nonneg (sq_nonneg _) (phi_pos _).le) (by positivity)
  have hh : p.β^2+(∫ x, p.Δ x^2 ∂p.ref) ≤ 2^43*M :=
    p.energy_bound.trans_eq (by unfold M;ring)
  have he : 768*p.ε^2*p.B*phi (2*p.B) ≤ 768*M := by
    refine p.extra_negligible.trans ?_
    have eq : 768*p.ε^2*phi p.B/p.B^8 = 768*M/p.B := by unfold M;ring
    rw [eq,div_le_iff₀ hb]
    nlinarith [p.big]
  rw [show 2^46*p.ε^2*phi p.B/p.B^7 = 2^46*M by unfold M;ring]
  linarith [p.cost_integral,sq_nonneg p.β]

/-- The two bounds (sharptransport) on the explicitly normalized projection. -/
theorem sharp_transport :
    InBand p.h p.ε p.law ∧ InBand (p.h-p.β) p.ε p.X ∧
    MeasurePreserving (fun w => w+p.Δ w) (gaussianReal 0 p.ν) p.X ∧
    (∫ x, x ∂p.X) = 0 ∧
    klDiv p.X (gaussianReal 0 p.ν) ≤ ENNReal.ofReal (5*2^30*p.ε^2*phi p.B/p.B^5) ∧
    Integrable (fun w => p.Δ w^2*(1+w^2/p.B^2)) (gaussianReal 0 p.ν) ∧
    p.β^2 + (∫ w, p.Δ w^2*(1+w^2/p.B^2) ∂gaussianReal 0 p.ν) ≤
      2^46*p.ε^2*phi p.B/p.B^7 :=
  ⟨p.band,p.X_band,p.Δ_map,p.X_mean,p.sharp_KL,p.cost_int,p.sharp_cost⟩

end Edge

end
end V8.RealModel
