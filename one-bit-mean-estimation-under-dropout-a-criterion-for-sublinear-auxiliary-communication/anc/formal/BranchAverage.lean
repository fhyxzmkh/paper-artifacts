import FrameBridge
import CountBayes
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1600000
variable {A Ω X : Type*} [MeasurableSpace A] [MeasurableSpace Ω] [MeasurableSpace X]

def wordAverage (k : PhysicalKernel Ω X) (f : AuxWord → Ω → ℝ) (x : Ω) :=
  ∑' m, probAt k m x * f m x

theorem average_word (k : PhysicalKernel Ω X) (f : AuxWord → Ω → ℝ)
    (hf : Payable k f)
    (hs : Summable (fun m => ∫ x, ‖probAt k m x * f m x‖ ∂k.law)) :
    valueAt k f = ∫ x, wordAverage k f x ∂k.law :=
  integral_tsum_of_summable_integral_norm hf.each hs

/-- E is the branch event in the full joint experiment. The fair weight
    refers to the prior, with no restriction on its value on a public slice. -/
theorem fair_branch (ν : Measure A) [IsProbabilityMeasure ν] (K : Kernel A Ω)
    [IsMarkovKernel K] (k : A → PhysicalKernel Ω X)
    (f : A → AuxWord → Ω → ℝ) (E : Set (A × Ω)) (hE : MeasurableSet E)
    (fair : (ν ⊗ₘ K).real E = 1/2)
    (law : ∀ᵐ a ∂ν, (k a).law = K a)
    (cost : ∀ᵐ a ∂ν, Payable (k a) (f a))
    (absolute : ∀ᵐ a ∂ν, Summable (fun m => ∫ x, ‖probAt (k a) m x * f a m x‖ ∂(k a).law))
    (mask : ∀ a x, (a,x) ∉ E → ∀ m, f a m x = 0)
    (hi : Integrable (fun z : A × Ω => wordAverage (k z.1) (f z.1) z.2) (ν ⊗ₘ K)) :
    2 * (∫ a, valueAt (k a) (f a) ∂ν) =
      ∫ z, wordAverage (k z.1) (f z.1) z.2 ∂cond (ν ⊗ₘ K) E := by
  let g (z : A × Ω) := wordAverage (k z.1) (f z.1) z.2
  have hm : E.indicator g = g := by
    funext z
    by_cases hz : z ∈ E
    · exact Set.indicator_of_mem hz _
    · rw [Set.indicator_of_notMem hz]
      simp [g,wordAverage,mask z.1 z.2 hz]
  have hav : (∫ a, valueAt (k a) (f a) ∂ν) = ∫ z, g z ∂ν ⊗ₘ K := by
    rw [Measure.integral_compProd (f:=g) hi]
    apply integral_congr_ae
    filter_upwards [law,cost,absolute] with a hl hc ha
    rw [average_word _ _ hc ha,hl]
  change _ = ∫ z, g z ∂cond (ν ⊗ₘ K) E
  unfold ProbabilityTheory.cond
  unfold Measure.real at fair
  rw [hav,integral_smul_measure,ENNReal.toReal_inv,fair,smul_eq_mul,← integral_indicator hE,hm]
  norm_num

variable {ι U Y : Type*} [Fintype ι] [MeasurableSpace U] [MeasurableSpace Y]
  {B b l : ℝ}

/-- The law of the physical channel is specified by the original
    experiment conditioned on the observed count event. -/
def countPacket (a : BeforeCounts ι U Y) (k : PhysicalKernel (Y × (ι → U)) X)
    (law : k.law = cond (a.labels ⊗ₘ a.K) a.observed)
    (bounds : FrameBounds (afterCounts a) B b)
    (len : wordLengthFinite k)
    (hf : ∀ j, Payable k (firstTerm (afterCounts a) j))
    (hg : ∀ j, Payable k (secondTerm (afterCounts a) j))
    (meas : ∀ j m, Measurable (candidate (afterCounts a) B b l j m)) :
    Packet ι U Y X B b l where
  w := afterCounts a
  k := k
  law := law.trans (afterCounts_law a).symm
  bounds := bounds
  len := len
  hf := hf
  hg := hg
  meas := meas

end Dropout

#print axioms Dropout.average_word
#print axioms Dropout.fair_branch
