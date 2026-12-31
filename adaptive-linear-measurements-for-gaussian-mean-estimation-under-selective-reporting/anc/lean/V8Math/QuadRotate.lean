import V8Math.QuadProfile

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem quad_ramp_shift (t w : ℝ) :
    millRamp 0.038 (w/√2-t) = millRamp quadH (w-quadOffset t) := by
  have he : (w/√2-t)/0.038 = (w-quadOffset t)/quadH := by
    unfold quadOffset quadH
    field_simp
  simp only [millRamp,he]

theorem quad_ramp_sum {r : ℝ} (hr : quadH ≤ r) (d : ℝ) :
    millRamp quadH (r+d)+millRamp quadH (r-d) = quadProfile r d := by
  rcases le_total 0 d with hd|hd
  · rw [quadProfile,abs_of_nonneg hd,millRamp_high quad_h_pos (by linarith : quadH ≤ r+d)]
  rw [quadProfile,abs_of_nonpos hd,sub_neg_eq_add,
    millRamp_high quad_h_pos (by linarith : quadH ≤ r-d),add_comm]

theorem quad_ramp_orient {r s : ℝ} (hs : s = 1 ∨ s = -1)
    (he : s*r = |r|) (hr : quadH ≤ |r|) (d : ℝ) :
    millRamp quadH (r+d)+millRamp quadH (r-d) = s*quadProfile |r| d := by
  rcases hs with h|h <;> subst s
  · rw [one_mul] at he
    rw [one_mul,← he]
    exact quad_ramp_sum (he.symm ▸ hr) d
  rw [neg_one_mul] at he
  have hp := quad_ramp_sum hr d
  rw [← he,show -r+d = -(r-d) by ring,show -r-d = -(r+d) by ring,
    millRamp_odd,millRamp_odd] at hp
  rw [← he];linarith

theorem quad_pair (t w d : ℝ) :
    millPair t ((w+d)/√2) ((w-d)/√2) = w-quadOffset t := by
  rw [millPair_raw];congr 1
  exact congrArg Prod.fst (turnPair_involution (w,d,0))

def quadP (r : ℝ) := √2*capBiasUnit*r

theorem quad_pair_split {t w : ℝ} (ht : |t| ≤ 0.022) (hg : w-quadOffset t ∈ millGate)
    (d : ℝ) :
    millSplit t ((w+d)/√2) ((w-d)/√2) =
      quadP (w-quadOffset t)-quadSide w*quadProfile |w-quadOffset t| d := by
  obtain ⟨hs,hr,_⟩ := quad_position ht hg
  rw [millSplit_formula,quad_pair,quad_ramp_shift,quad_ramp_shift,
    show w+d-quadOffset t = w-quadOffset t+d by ring,
    show w-d-quadOffset t = w-quadOffset t-d by ring,
    quad_ramp_orient (quad_side _) hs (by linarith)]
  rfl

end
end V8.RealModel
