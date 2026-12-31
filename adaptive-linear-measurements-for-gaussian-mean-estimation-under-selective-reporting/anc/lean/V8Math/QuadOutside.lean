import V8Math.QuadBounds

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

theorem quad_outer_bound {w t : ℝ} {j : ℕ} (hj : j = 1 ∨ j = 2) (ht : |t| ≤ 0.022)
    (hr : 10 ≤ |w-quadOffset t|) :
    9.96 < |w| ∧ |quadReduced j t w/quadScale j| ≤ 100*w^2 := by
  have hd := quad_offset_small ht
  have hw : 9.96 < |w| := by linarith [abs_sub w (quadOffset t)]
  have hx : 3+1.13*|w-quadOffset t| ≤ 2*|w| := by linarith [abs_sub w (quadOffset t)]
  have hq : 9.96*|w| ≤ w^2 := by nlinarith [sq_abs w]
  have hg : w-quadOffset t ∉ millGate := fun h => by linarith only [hr,h.2]
  refine ⟨hw,?_⟩
  simp only [quadReduced,ite_eq_right hg,abs_div,abs_mul]
  obtain ⟨h1,h2⟩ := quad_stay_bound ht (w-quadOffset t)
  rcases hj with h|h <;> subst j
  · rw [quadScale,ite_eq_left rfl,abs_of_pos (by norm_num : (0:ℝ) < 0.012),
      div_le_iff₀ (by norm_num)]
    apply (mul_le_mul (h1.trans hx) (quad_L_bound w) (abs_nonneg _) (by positivity)).trans
    linarith only [hq,abs_nonneg w]
  rw [quadScale,ite_eq_right (by decide),abs_one,div_one]
  have hu := h2.trans (pow_le_pow_left₀ (by positivity) hx 2)
  rw [mul_pow,sq_abs] at hu
  apply (mul_le_mul hu (quad_L_bound w) (abs_nonneg _) (by positivity)).trans
  linarith only [sq_nonneg w]

theorem quad_square_tiny : (∫ x, halfSquare 9.96 x ∂standardG) ≤ 1/10^18 := by
  have hq : Q 9.96 ≤ phi 9.96 := by linarith only [mills 9.96,Q_pos 9.96]
  have hp : phi 9.96 ≤ exp (-49) := by
    have hv (x : ℝ) : phi x = phi 0*exp (-x^2/2) := by rw [phi_eq,phi_eq];simp
    rw [hv]
    refine (mul_le_of_le_one_left (exp_pos _).le ?_).trans (exp_le_exp.mpr (by norm_num))
    linarith only [capBiasUnit_density,biasUnit_upper]
  have hh : (2.7:ℝ)^49 ≤ exp 49 := by
    calc
      _ ≤ (exp 1)^49 := pow_le_pow_left₀ (by norm_num)
        (by linarith only [Real.exp_one_gt_d9]) _
      _ = _ := by rw [← Real.exp_natCast_mul];norm_num
  rw [Real.exp_neg] at hp
  rw [halfSquare_mean]
  linarith only [hq,hp,inv_anti₀ (by norm_num) hh]

def quadEnvelope (w : ℝ) := 100*(halfSquare 9.96 w + halfSquare 9.96 (-w))

theorem quad_envelope : MeanCeiling standardG quadEnvelope (2/10^16) := by
  have hn : MeasurePreserving (fun z : ℝ => -z) standardG standardG := standardG_neg_preserve
  have hi : MeanCeiling standardG (halfSquare 9.96) (1/10^18) :=
    ⟨halfSquare_int _,quad_square_tiny⟩
  have hj : MeanCeiling standardG (fun x => halfSquare 9.96 (-x)) (1/10^18) :=
    ⟨hn.integrable_comp_of_integrable hi.int,by rw [← preserved_integral hn (halfSquare_meas 9.96)];exact hi.bound⟩
  exact ((hi.add hj).scale (by norm_num : (0:ℝ) ≤ 100)).relax (by norm_num)

theorem quad_outside {w t : ℝ} {j : ℕ} (hj : j = 1 ∨ j = 2) (ht : |t| ≤ 0.022)
    (hr : 10 ≤ |w-quadOffset t|) :
    |quadReduced j t w/quadScale j| ≤ quadEnvelope w := by
  obtain ⟨hw,hu⟩ := quad_outer_bound hj ht hr
  unfold quadEnvelope
  apply hu.trans
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  rcases lt_abs.mp hw with hl|hl
  · rw [show halfSquare 9.96 w = w^2 from indicator_of_mem (mem_Ioi.mpr hl) _]
    exact le_add_of_nonneg_right (halfSquare_nonneg _ _)
  rw [show halfSquare 9.96 (-w) = (-w)^2 from indicator_of_mem
    (mem_Ioi.mpr (by linarith : 9.96 < -w)) _,neg_sq]
  exact le_add_of_nonneg_left (halfSquare_nonneg _ _)

end
end V8.RealModel
