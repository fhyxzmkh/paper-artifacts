import CountPosterior
import PhysicalInput
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1800000

/-- Strict inequalities in both directions. The thresholds can repeat. -/
def inWindow (k v : ℝ) := (Set.Ioo (v-k) v).indicator (fun _ => (1:ℝ))

theorem translated_hit (k v u : ℝ) :
    inWindow k v u = if u < v ∧ v < u+k then 1 else 0 := by
  have he : u ∈ Set.Ioo (v-k) v ↔ u < v ∧ v < u+k :=
    ⟨fun h => ⟨h.2,by linarith [h.1]⟩,fun h => ⟨by linarith [h.2],h.1⟩⟩
  simp only [inWindow,Set.indicator,he]

theorem hit_integrable (k v : ℝ) : Integrable (inWindow k v) := by
  unfold inWindow
  exact (integrableOn_const (measure_Ioo_lt_top.ne)).integrable_indicator measurableSet_Ioo

theorem hit_average {k : ℝ} (hk : 0 ≤ k) (v L : ℝ) :
    (∫ u in Set.Ioc 0 L, inWindow k v u) ≤ k := by
  have h0 : 0 ≤ᵐ[volume] inWindow k v :=
    Filter.Eventually.of_forall (fun u => by rw [translated_hit]; split <;> norm_num)
  have h := setIntegral_le_integral (μ:=volume) (s:=Set.Ioc 0 L) (hit_integrable k v) h0
  apply h.trans
  unfold inWindow
  rw [integral_indicator measurableSet_Ioo,setIntegral_const,smul_eq_mul,mul_one,
    Real.volume_real_Ioo_of_le (by linarith : v-k ≤ v)]
  linarith

variable {ι : Type*} [Fintype ι]
def windowSize (k : ℝ) (x : ι → ℝ) (u : ℝ) := ∑ i, inWindow k (x i) u

theorem windowSize_integrable (k : ℝ) (x : ι → ℝ) :
    Integrable (windowSize k x) :=
  integrable_finsetSum _ (fun i _ => hit_integrable k (x i))

theorem windowSize_first {k : ℝ} (x : ι → ℝ) (hk : 0 < k)
    (hs : 2*k ≤ Fintype.card ι) :
    (∫ u in Set.Ioc 0 ((Fintype.card ι:ℝ)-k), windowSize k x u) /
      ((Fintype.card ι:ℝ)-k) ≤ 2*k := by
  let L := (Fintype.card ι:ℝ)-k
  have hl : 0 < L := by unfold L; linarith
  rw [div_le_iff₀ hl]
  unfold windowSize
  rw [integral_finsetSum _ (fun i _ => (hit_integrable k (x i)).integrableOn)]
  apply (sum_le_sum (s:=univ) (fun i _ => hit_average hk.le (x i) L)).trans
  rw [sum_const,card_univ,nsmul_eq_mul]
  unfold L
  nlinarith

theorem mixed_first {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (x : Ω → ι → ℝ) (k : Ω → ℝ) (K : ℝ)
    (hk : ∀ o, 0 < k o ∧ k o ≤ K ∧ 2*k o ≤ Fintype.card ι)
    (hi : Integrable (fun o => (∫ u in Set.Ioc 0 ((Fintype.card ι:ℝ)-k o),
        windowSize (k o) (x o) u) / ((Fintype.card ι:ℝ)-k o)) μ) :
    (∫ o, (∫ u in Set.Ioc 0 ((Fintype.card ι:ℝ)-k o), windowSize (k o) (x o) u) /
      ((Fintype.card ι:ℝ)-k o) ∂μ) ≤ 2*K := by
  have h := integral_mono hi (integrable_const (2*K)) (fun o =>
    (windowSize_first (x o) (hk o).1 (hk o).2.2).trans
      (mul_le_mul_of_nonneg_left (hk o).2.1 (by norm_num)))
  simpa using h


/-- Simultaneous control over both outer quarters and the whole window.
    The two bad-quarter bounds are the conditional Markov and gap estimates. -/
theorem quarters_good {c D badL badR badAll good : ℝ} (hc : 16384*c^2*D ≤ 1/4)
    (hl : badL ≤ 8*(32*c)^2*D) (hr : badR ≤ 8*(32*c)^2*D)
    (ht : badAll ≤ 2/16) (hg : 1 ≤ good+badL+badR+badAll) : 1/2 ≤ good := by
  linarith

theorem roster_concentration {c η k mean failure : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hk : 0 < k)
    (hs : 4 ≤ c*η^2*k) (hm : 2*c*k ≤ mean)
    (hcheb : failure ≤ 4/(η^2*mean)) : failure ≤ 1/2 := by
  have hm' : 0 < mean := lt_of_lt_of_le (by positivity) hm
  apply hcheb.trans
  rw [div_le_iff₀ (by positivity)]
  linarith [mul_le_mul_of_nonneg_left hm (sq_nonneg η)]

theorem survivor_fraction {η α l m : ℝ}
    (hη : 0 < η) (hl : 0 < l) (ha : α ≤ 1-η)
    (hm : m ≤ (1+η/2)*(α*l)) : m ≤ (1-η/2)*l := by
  have h : (1+η/2)*α ≤ 1-η/2 := by
    nlinarith [mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 1+η/2)]
  rw [← mul_assoc] at hm
  exact hm.trans (mul_le_mul_of_nonneg_right h hl.le)

def fluctuationFloor (c η : ℝ) := c^2*η/(64*16^3)

theorem fluctuation_floor {c η k l m variance z2 : ℝ}
    (hc : 0 < c) (hη : 0 < η) (hk : 0 < k) (hl : 1 < l) (hm : 0 < m)
    (size : m ≤ 2*16*k) (frac : m ≤ (1-η/2)*l)
    (hvar : c^2/(4*16^2) ≤ variance)
    (hz : variance*(l-m)/(m*(l-1)) ≤ z2) :
    4*fluctuationFloor c η ≤ k*z2 := by
  have hp : 0 < l-1 := by linarith
  have hg : η/2*(l-1) ≤ l-m := by linarith
  have ht : c^2/(4*16^2) * (η/2*(l-1)) ≤ variance*(l-m) :=
    mul_le_mul hvar hg (by positivity) (by linarith [sq_nonneg c])
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hz hk.le)
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)]
  unfold fluctuationFloor
  linarith [mul_le_mul_of_nonneg_left ht hk.le,
    mul_le_mul_of_nonneg_left size (show 0 ≤ c^2*η*(l-1) by positivity)]

theorem geometric_signal {c η V good freq : ℝ} (hη : 0 < η)
    (hgood : 1/2 ≤ good) (hfreq : 1/2 ≤ freq)
    (hV : good * freq * (4*fluctuationFloor c η) ≤ V) : fluctuationFloor c η ≤ V := by
  have h : 1/4 ≤ good*freq := by nlinarith
  have hp : 0 ≤ fluctuationFloor c η := by unfold fluctuationFloor; positivity
  nlinarith [mul_le_mul_of_nonneg_right h hp]

end Dropout

#print axioms Dropout.translated_hit
#print axioms Dropout.hit_integrable
#print axioms Dropout.hit_average
#print axioms Dropout.windowSize_integrable
#print axioms Dropout.windowSize_first
#print axioms Dropout.mixed_first
#print axioms Dropout.quarters_good
#print axioms Dropout.roster_concentration
#print axioms Dropout.survivor_fraction
#print axioms Dropout.fluctuation_floor
#print axioms Dropout.geometric_signal
