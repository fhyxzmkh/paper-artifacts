import V8Math.BitIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

theorem threshold_max {l t : ℝ} (hl : 1 ≤ l) (ht : 3.78 ≤ t) :
    support l t ≤ support l (cut l) := by
  have hp : 0 < l := by linarith
  rw [← K_tail,← K_tail]
  rcases le_total 3.78 (r l) with hr|hr
  · rw [cut,max_eq_left hr]
    exact positive_integral_max (intK _) (fun _ => K_pos hp) measurableSet_Ioi
  · rw [cut,max_eq_right hr,← integral_indicator measurableSet_Ioi,
      ← integral_indicator measurableSet_Ioi]
    apply integral_mono ((intK _).indicator measurableSet_Ioi) ((intK _).indicator measurableSet_Ioi)
    intro z
    by_cases hz : t < z
    · simp [hz,ht.trans_lt hz]
    · by_cases hh : 3.78 < z
      · have h := ((K_pos hp).mpr (hr.trans_lt hh)).le
        simp [hz,hh,h]
      · simp [hz,hh]

theorem support_sup {l : ℝ} (hl : 1 ≤ l) :
    sSup (support l '' Ici 3.78) = support l (cut l) := by
  apply IsGreatest.csSup_eq
  refine ⟨⟨cut l,show (3.78:ℝ) ≤ cut l from le_max_right _ _,rfl⟩,?_⟩
  rintro _ ⟨t,ht,rfl⟩
  exact threshold_max hl ht

theorem event_support {l : ℝ} (hl : 1.001 ≤ l) {E : Set ℝ} (he : MeasurableSet E) :
    supportValue l (alpha l)
      (eventProb (-1) E) (eventProb (-0.59) E) (eventProb 0.661 E) (eventProb 1 E) ≤
      support l (cut l) := by
  have hp : 1 ≤ l := by linarith
  have ha : alpha l ∈ Icc (0:ℝ) 0.03 := ⟨(alpha_range hp).1,(alpha_range hp).2.le⟩
  rcases le_or_gt (1/2) (eventProb (-1) E) with h₁|h₁
  · exact (common_first he hl ha alpha_zero h₁).trans (support_nonneg hp)
  by_cases h : 1/2 ≤ eventProb (-0.59) E ∨ 1/2 ≤ eventProb 0.661 E ∨ 1/2 ≤ eventProb 1 E
  · exact (remaining_common he hl ha h₁.le h).trans (support_nonneg hp)
  push Not at h
  obtain ⟨h₂,h₃,h₄⟩ := h
  have hh := (positive_integral_max (intJoint l) (positive_region hp) he).trans (joint_tail hp)
  rw [joint_value _ he] at hh
  rw [supportValue,(event_rare h₁.le).2,(event_rare h₂.le).1,(event_rare h₃.le).2,(event_rare h₄.le).1]
  exact hh

theorem candidate_support {f : Encoder} (hf : Candidate f) {l : ℝ} (hl : 1.001 ≤ l) :
    f.lower (-0.59)/l - f.upper (-1) ≤ support l (cut l) := by
  have h := f.layers_support (-1) (-0.59) 0.661 1 l (alpha l) (support l (cut l))
    (fun _ he => event_support hl he)
  exact le_trans (le_add_of_nonneg_right (mul_nonneg (alpha_range (by linarith : 1 ≤ l)).1
    (sub_nonneg.mpr hf.2.2.le))) h

theorem bitsupport {f : Encoder} (hf : Candidate f) {l : ℝ} (hl : 1.001 ≤ l) :
    f.lower (-0.59)/l - f.upper (-1) ≤ sSup (support l '' Ici 3.78) := by
  rw [support_sup (by linarith : 1 ≤ l)]
  exact candidate_support hf hl

theorem first_support : 1.001 * support 1.001 (cut 1.001) ≤ 0.000002 := by
  rw [cut,max_eq_right root_first.le,support,right,left,
    show (3.78:ℝ)+0.59 = 4.37 by norm_num,show (3.78:ℝ)+1 = 4.78 by norm_num]
  norm_num
  linarith [site437.2.2.2,site478.2.2.1]

theorem candidate_linear {f : Encoder} (hf : Candidate f) :
    f.lower (-0.59)-f.upper (-1) ≤ 0.001*f.upper (-1)+0.000002 := by
  have h := candidate_support hf (le_refl 1.001)
  rw [sub_le_iff_le_add,div_le_iff₀ (by norm_num)] at h
  linarith [first_support]

end PrivateBit

end
end V8.RealModel
