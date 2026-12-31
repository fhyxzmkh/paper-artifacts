import V8Math.MillSpareMean

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

theorem millSpare_inner {t v : ℝ} (hv : |v-t| ≤ 0.038) : |millSpare t v| ≤ 1 := by
  apply (millScore_smaller _).trans
  have hp := mul_le_mul_of_nonneg_right biasUnit_upper (abs_nonneg (v-t))
  have hb := biasUnit_pos
  unfold rawSignScore
  rcases lt_trichotomy (v-t) 0 with hl|hl|hl
  · rw [show signStep (v-t) = -1 by simp [signStep,hl,not_lt.mpr hl.le],abs_le]
    rw [abs_of_neg hl] at hv hp
    constructor <;> nlinarith
  · rw [hl];norm_num [signStep]
  rw [show signStep (v-t) = 1 by simp [signStep,hl],abs_le]
  rw [abs_of_pos hl] at hv hp
  constructor <;> nlinarith

def spareRead (t : ℝ) := (spareRegion t).indicator (1 : ℝ × ℝ → ℝ)

theorem spareRead_moment {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hp : MillLaw P) (hq : MillLaw Q) {t : ℝ} (ht : |t| ≤ 0.022) :
    MeanCeiling (P.prod Q) (spareRead t) 0.23 := by
  refine ⟨(integrable_const _).indicator (spareRegion_meas _),?_⟩
  rw [spareRead,integral_indicator_one (spareRegion_meas _)]
  exact (millGate_cost hp hq ht).le

theorem spare_first_motion (t x u : ℝ) (p : ℝ × ℝ) :
    |spareSlice t x p-spareSlice t u p| ≤ ((1/0.038)*|x-u|)*spareRead t p := by
  rw [spareSlice,spareSlice,millAt_pair,millAt_pair,spareRead]
  by_cases hh : millPair t p.1 p.2 ∈ millGate
  · have he : p ∉ spareRegion t := fun h => h hh
    rw [ite_eq_left hh,ite_eq_left hh,indicator_of_notMem he,sub_self,abs_zero,mul_zero]
  rw [ite_eq_right hh,ite_eq_right hh,indicator_of_mem (show p ∈ spareRegion t from hh),
    Pi.one_apply,mul_one,millNext,millNext,add_sub_add_left_eq_sub]
  exact millSpare_lip _ _ _

theorem spare_second_motion {t x : ℝ} (ht : |t| ≤ 0.022) (hx : |x| ≤ 10) (p : ℝ × ℝ) :
    |spareSlice t x p^2-spareSlice t 0 p^2| ≤
      ((1/0.038)*|x|)*(2*|gainMean (millPair t p.1 p.2)|+8.02*spareRead t p) := by
  rw [spareSlice,spareSlice,millAt_pair,millAt_pair,spareRead]
  by_cases hh : millPair t p.1 p.2 ∈ millGate
  · have he : p ∉ spareRegion t := fun h => h hh
    rw [ite_eq_left hh,ite_eq_left hh,indicator_of_notMem he,sub_self,abs_zero]
    positivity
  rw [ite_eq_right hh,ite_eq_right hh,indicator_of_mem (show p ∈ spareRegion t from hh),
    Pi.one_apply,mul_one,millNext,millNext]
  apply (mill_square_diff _ _).trans
  rw [add_sub_add_left_eq_sub]
  apply mul_le_mul (by simpa only [sub_zero] using millSpare_lip t x 0) _ (by positivity) (by positivity)
  have hl : |millSpare t x| ≤ 7.02 :=
    millScore_local (by linarith only [abs_sub x t,hx,ht])
  have hu := millSpare_inner (show |0-t| ≤ 0.038 by simpa using ht.trans (by norm_num : (0.022:ℝ) ≤ 0.038))
  exact (add_le_add (abs_add_le _ _) (abs_add_le _ _)).trans (by linarith only [hl,hu])

end
end V8.RealModel
