import FiniteCapture
import BatchFrame
open MeasureTheory ProbabilityTheory Matrix Real Finset InnerProductSpace Filter Topology
namespace Polar
noncomputable section
variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "Mat" => Matrix J J ℝ
local notation "V" => Ambient n
local notation "μG" => stdGaussian (Ambient n)

def deficit (B : ℕ) (u : ℝ) (n : ℕ) :=
  1 - (barrier B (quarter (dim n*u)⁻¹))^2/2

theorem white_capture {q : Policy V} {u : ℝ} {B : ℕ}
    (hu : 0 < u) (h : batched q k B u) {W : Answers k → V}
    (mw : Measurable W) (bw : ∀ h, opBall (W h)) :
    (√(dim n)*√u)⁻¹ *
      (∫ x, ⟪W ((play q k).hist x),x⟫_ℝ ∂μG) ≤ dim n * deficit B u n := by
  obtain ⟨b,a,c,rfl,e,f⟩ := h
  have hp := dim_pos n
  have cost (x) : (dim n*u)⁻¹ * spent q (b B) x ≤ dim n := by
    rw [inv_mul_le_iff₀ (by positivity)]
    linarith only [f x]
  let s := play q (b B)
  have bw' := fun h => op_to_frob (bw h)
  rw [reward_projection (play q (b B)) mw bw',← integral_const_mul]
  have hi : Integrable (fun x => ⟪W (s.hist x), est s x⟫_ℝ) μG :=
    ((est_int s).const_mul (√(dim n))).mono'
      (show Measurable (fun x => ⟪W (s.hist x),est s x⟫_ℝ) by
        have := s.mhist; have := est_meas s; fun_prop).aestronglyMeasurable
      (ae_of_all _ fun _ => decision_bound _ _ (bw' _))
  refine scalar_capture hp (by simp [dim]) (by positivity : 0 < (dim n*u)⁻¹)
    (frame_scale u hu) q b B a c e cost (hi.const_mul _) ?_
  intro x
  exact ⟨unvec (W (s.hist x)),bw _,(frame_pair u _ _).symm⟩

theorem rule_capture {q : Policy V} {u : ℝ} {B : ℕ}
    (hu : 0 < u) (h : batched q k B u) {W : Answers k → V}
    (mw : Measurable W) (bw : ∀ h, opBall (W h)) :
    (∫ x, gain q k W x ∂ensemble n) ≤ dim n * (√u * deficit B u n) := by
  have hp := dim_pos n
  let f := fun y => ⟪W ((play q k).hist y),y⟫_ℝ
  have mf : Measurable f := by unfold f; have := (play q k).mhist; fun_prop
  have e : gain q k W = fun x => f (white n x) / √(dim n) := funext (scaled_gain q k W)
  rw [e,integral_div,← integral_map (white n).measurable.aemeasurable mf.aestronglyMeasurable,
      (white_law n).map_eq,div_le_iff₀ (sqrt_pos.mpr hp)]
  have t := white_capture hu h mw bw
  rw [inv_mul_le_iff₀ (by positivity)] at t
  exact t.trans_eq (by ring)

end
end Polar

#print axioms Polar.white_capture
#print axioms Polar.rule_capture
