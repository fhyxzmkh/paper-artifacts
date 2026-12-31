import V8Math.ThresholdMass

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit
variable {n : ℕ} {L μ s M : ℝ}

def bound (n : ℕ) (L μ : ℝ) :=
  (a^2+2/(n*Q (threshold L-μ))) / localSlope (threshold L) μ ^ 2

theorem bound_shift (h : LargeLog n L) (hs : |s| ≤ 3)
    (hm : 0 < M) (hh : M ≤ n*Q (threshold L-μ)) (hl : L-s ≤ localSlope (threshold L) μ) :
    bound n L μ ≤ a^2/L^2 + 2*s*a^2/L^3+40/L^4 + (2/M)/(L/2)^2 := by
  have hp := h.pos
  have hx : L/2 ≤ L-s := by linarith [h.big,(abs_le.mp hs).2]
  have ht : 0 < L-s := by linarith
  unfold bound
  apply le_trans (b := (a^2+2/M)/(L-s)^2)
  · exact div_le_div₀ (by positivity) (add_le_add le_rfl
      (div_le_div_of_nonneg_left (by norm_num) hm hh)) (by positivity)
        (pow_le_pow_left₀ ht.le hl 2)
  rw [add_div,← div_pow]
  exact add_le_add (expansion_shift h hs).2
    (div_le_div_of_nonneg_left (by positivity) (by positivity)
      (pow_le_pow_left₀ (by positivity) hx 2))

theorem upper_negative (h : LargeLog n L) (hμ : μ ∈ Icc (-1:ℝ) 0) :
    bound n L μ ≤ leading L+80/L^4 := by
  have hp := h.pos
  obtain ⟨ha,hb⟩ := penalty_range h
  let s := 1.5+penalty L
  have hs : |s| ≤ 3 := by unfold s;rw [abs_le];constructor <;> linarith
  have hm : 100*L ≤ n*Q (threshold L-μ) := (threshold_mass h).trans
    (mul_le_mul_of_nonneg_left (Q_anti.antitone (by linarith [hμ.1])) h.npos.le)
  have hl : L-s ≤ localSlope (threshold L) μ := by
    apply le_trans _ (le_max_right _ _)
    unfold threshold s
    linarith [hμ.2]
  refine (bound_shift h hs (by positivity) hm hl).trans ?_
  have hc : 2*s*a^2+0.08 ≤ 4*a^2 := by
    unfold s
    linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg a),a_sq.1]
  have hv := div_le_div_of_nonneg_right hc (show 0 ≤ L^3 by positivity)
  have hg : 0 ≤ 4*a^2*Real.log L/L^4 := by
    have hh : 0 < Real.log L := by linarith [h.log_high]
    positivity
  rw [show 2/(100*L)/(L/2)^2 = 0.08/L^3 by ring,leading,
    show 80/L^4 = 40/L^4+40/L^4 by ring]
  rw [add_div] at hv
  linarith only [hv,hg,show 0 ≤ 40/L^4 by positivity]

theorem upper_positive (h : LargeLog n L) (hμ : 0 ≤ μ) :
    bound n L μ ≤ leading L+80/L^4 := by
  have hp := h.pos
  obtain ⟨ha,hb⟩ := penalty_range h
  let s := 2+penalty L
  have hs : |s| ≤ 3 := by unfold s;rw [abs_le];constructor <;> linarith
  have hm : L^2 ≤ n*Q (threshold L-μ) := (threshold_square h).trans
    (mul_le_mul_of_nonneg_left (Q_anti.antitone (by linarith)) h.npos.le)
  have hl : L-s ≤ localSlope (threshold L) μ := by
    apply le_trans _ (le_max_left _ _)
    apply le_trans _ (hazard_lower _)
    unfold threshold s
    linarith
  refine (bound_shift h hs (by positivity) hm hl).trans ?_
  rw [show a^2/L^2+2*s*a^2/L^3 + 40/L^4 + 2/L^2/(L/2)^2 =
    leading L + (28*a^2+48)/L^4 by unfold s penalty leading;field_simp;ring]
  exact add_le_add le_rfl (div_le_div_of_nonneg_right (by linarith [a_sq.2]) (by positivity))

theorem upper (h : LargeLog n L) :
    countRisk n (1/2) (threshold L) ≤ leading L+80/L^4 := by
  have hn : 0 < n := by exact_mod_cast h.npos
  refine (countRisk_le hn ⟨by norm_num,le_rfl⟩ _).trans ?_
  apply csSup_le (countLosses_nonempty _ (by norm_num) _)
  rintro x ⟨u,hu,p,he,rfl⟩
  let _ : ∀ i, IsProbabilityMeasure (p i) := fun i => (he i).1
  have hi : iIndepFun (fun i (y : Fin n → ℝ) => y i) (Measure.pi p) :=
    iIndepFun_pi (μ:=p) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hm (i : Fin n) : InBand u (1/2) ((Measure.pi p).map (Function.eval i)) := by
    rw [Measure.pi_map_eval]
    simpa using he i
  refine (count_local hn hu ⟨by norm_num,le_rfl⟩ (fun i => measurable_pi_apply i)
    hi hm (threshold L)).trans ?_
  rw [← a_radius]
  rcases le_total u 0 with hs|hs
  · exact upper_negative h ⟨hu.1,hs⟩
  · exact upper_positive h hs

end PrivateBit

end
end V8.RealModel
