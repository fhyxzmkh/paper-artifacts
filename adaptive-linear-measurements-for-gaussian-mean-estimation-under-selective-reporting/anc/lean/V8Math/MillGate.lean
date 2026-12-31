import V8Math.MillPairCost
import V8Math.GaussianBox

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def spareRegion (t : ℝ) := {p : ℝ × ℝ | millPair t p.1 p.2 ∉ millGate}
def spareLine (t : ℝ) := {x : ℝ | x-√2*t ∉ millGate}

theorem spareLine_meas (t : ℝ) : MeasurableSet (spareLine t) :=
  ((measurable_id'.sub_const _) millGate_meas).compl

theorem spareRegion_eq (t : ℝ) : spareRegion t = rawPair ⁻¹' spareLine t := by
  ext p
  change millPair t p.1 p.2 ∉ millGate ↔ rawPair p-√2*t ∉ millGate
  rw [millPair_raw]

theorem spareRegion_meas (t : ℝ) : MeasurableSet (spareRegion t) := by
  rw [spareRegion_eq]
  exact rawPair_meas (spareLine_meas _)

set_option maxRecDepth 5000 in
theorem mill_site : Q 1.608 < 0.054 := by
  have h := gaussianOK_sound 1.608 0.1095065917 0.0539175894 (by decide +kernel)
  push_cast at h
  linarith only [h.2.2.2]

variable {t : ℝ}

theorem millGate_tail (ht : |t| ≤ 0.022) :
    standardG.real (spareLine t) ≤ 0.127*capBiasUnit+2*Q 1.608 := by
  let a := √2*t
  have h₁ : |a| < 0.032 := by
    unfold a
    rw [abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    have hb : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
    exact (mul_le_mul hb ht (abs_nonneg _) (by norm_num)).trans_lt (by norm_num)
  have he : spareLine t ⊆ uIcc (a-0.127) (a+0.127) ∪ (Iio (-1.608) ∪ Ioi 1.608) := by
    intro x hx
    change ¬(0.127 < |x-a| ∧ |x-a| < 1.64) at hx
    by_cases hi : |x-a| ≤ 0.127
    · exact Or.inl (mem_uIcc.mpr (Or.inl ⟨by linarith [(abs_le.mp hi).1],
        by linarith [(abs_le.mp hi).2]⟩))
    have hh := le_of_not_gt (show ¬ |x-a| < 1.64 from fun h => hx ⟨lt_of_not_ge hi,h⟩)
    right
    rcases le_abs.mp hh with h|h
    · right;exact mem_Ioi.mpr (by linarith [(abs_lt.mp h₁).1])
    left;exact mem_Iio.mpr (by linarith [(abs_lt.mp h₁).2])
  apply (measureReal_mono he).trans
  apply (measureReal_union_le _ _).trans
  apply (add_le_add (normal_interval _ _) (measureReal_union_le _ _)).trans
  rw [standardG_lt,neg_neg,real_tail,sub_zero,show a-0.127-(a+0.127) = -0.254 by ring,
    abs_of_neg (by norm_num : (-0.254:ℝ) < 0)]
  linarith only [capBiasUnit_density]

theorem millGate_cost {P R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure R]
    (hp : MillLaw P) (hr : MillLaw R) (ht : |t| ≤ 0.022) :
    (P.prod R).real (spareRegion t) < 0.23 := by
  have h := ((hp.prod hr).map rawPair_preserving).event (spareLine t)
  rw [Measure.real_def,Measure.map_apply rawPair_meas (spareLine_meas _),← spareRegion_eq] at h
  apply h.trans_lt
  linarith only [millGate_tail ht,mill_site,biasUnit_upper]

end
end V8.RealModel
