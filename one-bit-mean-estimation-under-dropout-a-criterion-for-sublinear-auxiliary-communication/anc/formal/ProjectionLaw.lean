import OrdinaryMixture
import CountPosterior
import ResidualMean
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1900000
variable {K : ℝ} (a : Ordinary K)

def scaleAt (j : ℕ) := margin a/2^j

theorem scale_valid (j : ℕ) : ValidStep a (scaleAt a j) := by
  have hp := (margin_bounds a).1
  unfold scaleAt
  exact ⟨by positivity,div_le_self hp.le (one_le_pow₀ (by norm_num))⟩

theorem window_scale_square (j : ℕ) : scaleAt a j ^ 2 = margin a ^ 2 / 4^j := by
  unfold scaleAt
  rw [div_pow,← pow_mul,mul_comm j,pow_mul]
  norm_num

def atScale (j : ℕ) := ordinarySlice a (scale_valid a j)
def projectionAt (j r : ℕ) := (atScale a j).Δ r / (atScale a j).π r

theorem count_projection (j : ℕ) (h : ℕ → ℝ) :
    (∑ r ∈ range (a.xs.length+1), (atScale a j).π r * projectionAt a j r * h r) =
      windowAvg (margin a) (fun p => countRemainder p (scaleAt a j) a.xs h) := by
  rw [← unsigned_cancel _ a.z _ _ _ (by linarith [(margin_bounds a).2]) a.mean,
    ← signed_table a (scaleAt a j) h]
  apply sum_congr rfl
  intro r hr
  have h1 : r ≤ a.xs.length := Nat.le_of_lt_succ (mem_range.mp hr)
  unfold projectionAt
  change (atScale a j).π r * _ * _ = (atScale a j).Δ r * h r
  by_cases hz : (atScale a j).π r = 0
  · have hb := (atScale a j).bound r hr
    rw [hz,mul_zero,abs_nonpos_iff] at hb
    simp [hz,hb]
  field_simp

abbrev Readout := ℕ × ℕ

def pointLaw (x : Readout) (w : ℝ) : Measure Readout := ENNReal.ofReal w • Measure.dirac x

theorem point_integrable (x : Readout) (w : ℝ) (h : Readout → ℝ) :
    Integrable h (pointLaw x w) :=
  (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top

theorem point_mean (x : Readout) (w : ℝ) (hw : 0 ≤ w) (h : Readout → ℝ) :
    (∫ y, h y ∂pointLaw x w) = w * h x := by
  rw [pointLaw,integral_smul_measure,integral_dirac,ENNReal.toReal_ofReal hw,smul_eq_mul]

/-- The reference half is represented by the disjoint sentinel (F,0).
    Only the projection and its observables are retained. -/
def readoutLaw (F : ℕ) : Measure Readout :=
  pointLaw (F,0) (1/2) + ∑ j ∈ range F, ∑ r ∈ range (a.xs.length+1),
    pointLaw (j,r) ((atScale a j).π r / F / 2)

def readoutZ (F : ℕ) (x : Readout) :=
  if x.1 < F then projectionAt a x.1 x.2 else 0

theorem readout_integrable (F : ℕ) (h : Readout → ℝ) :
    Integrable h (readoutLaw a F) := by
  unfold readoutLaw
  simp only [integrable_add_measure,integrable_finsetSum_measure,point_integrable,
    implies_true,and_self]

theorem readout_integral (F : ℕ) (h : Readout → ℝ) :
    (∫ x, h x ∂readoutLaw a F) = 1/2*h (F,0) +
      (∑ j ∈ range F, ∑ r ∈ range (a.xs.length+1), (atScale a j).π r * h (j,r))/F/2 := by
  have hi (j : ℕ) (_ : j ∈ range F) :
      Integrable h (∑ r ∈ range (a.xs.length+1), pointLaw (j,r) ((atScale a j).π r/F/2)) :=
    integrable_finsetSum_measure.mpr (fun _ _ => point_integrable _ _ h)
  unfold readoutLaw
  rw [integral_add_measure (point_integrable _ _ h) (integrable_finsetSum_measure.mpr hi),
    point_mean _ _ (by norm_num),integral_finsetSum_measure hi,Finset.sum_div,Finset.sum_div]
  congr 1
  apply sum_congr rfl
  intro j _
  rw [integral_finsetSum_measure (fun _ _ => point_integrable _ _ _),Finset.sum_div,Finset.sum_div]
  apply sum_congr rfl
  intro r hr
  have hp := (atScale a j).hp r hr
  rw [point_mean _ _ (by positivity)]
  ring

theorem readout_probability {F : ℕ} (hF : 0 < F) :
    IsProbabilityMeasure (readoutLaw a F) := by
  have h := readout_integral a F (fun _ => 1)
  have h1 (j : ℕ) : ∑ r ∈ range (a.xs.length+1), (atScale a j).π r = 1 :=
    (atScale a j).mass
  simp only [mul_one,h1,sum_const,card_range,nsmul_eq_mul,integral_const,smul_eq_mul] at h
  have hn : (F:ℝ) ≠ 0 := by positivity
  rw [div_self hn] at h
  have he : (readoutLaw a F).real Set.univ = 1 := by linarith
  constructor
  unfold Measure.real at he
  by_cases ht : readoutLaw a F Set.univ = ⊤
  · simp [ht] at he
  rw [← ENNReal.ofReal_toReal ht,he,ENNReal.ofReal_one]

def sumEnergy (F : ℕ) := ∑ j ∈ range F, residualMass (atScale a j)

theorem readout_square (F : ℕ) :
    (∫ x, (readoutZ a F x)^2 ∂readoutLaw a F) = sumEnergy a F / F / 2 := by
  rw [readout_integral,show readoutZ a F (F,0) = 0 by simp [readoutZ]]
  simp only [ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero,zero_add]
  unfold sumEnergy
  suffices (∑ j ∈ range F, ∑ r ∈ range (a.xs.length+1),
      (atScale a j).π r * readoutZ a F (j,r)^2) =
      ∑ j ∈ range F, residualMass (atScale a j) by rw [this]
  apply sum_congr rfl
  intro j hj
  simp only [readoutZ,mem_range.mp hj,ite_true]
  rfl

end Dropout

#print axioms Dropout.scale_valid
#print axioms Dropout.window_scale_square
#print axioms Dropout.count_projection
#print axioms Dropout.point_integrable
#print axioms Dropout.point_mean
#print axioms Dropout.readout_integrable
#print axioms Dropout.readout_integral
#print axioms Dropout.readout_probability
#print axioms Dropout.readout_square
