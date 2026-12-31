import V8Math.ChargeSum
import V8Math.ReferenceCost

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {r s R : ℝ} {l j : ℕ} {f : ℝ → ℝ}

variable {v : NNReal} {g : ℝ → ℝ}

def standardizedShift (v : NNReal) (g : ℝ → ℝ) (x : ℝ) := g (√(v:ℝ)*x)

theorem standardizedShift_meas (v : NNReal) (mg : Measurable g) :
    Measurable (standardizedShift v g) := mg.comp (standard_scale v).measurable

theorem standardizedShift_energy (mg : Measurable g) (v : NNReal) :
    priorEnergy (standardizedShift v g) = ∫ w, g w^2 ∂gaussianReal 0 v :=
  (preserved_integral (standard_scale v) (f := fun x => g x^2) (by fun_prop)).symm

theorem standardizedShift_support (hv : 1/2 ≤ (v:ℝ))
    (hg : ∀ w, R < |w| → g w = 0) : InRange R (standardizedShift v g) := by
  intro u hu
  apply hg
  rw [abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  have hh : 1/2 ≤ √(v:ℝ) := by
    apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
    rw [Real.sq_sqrt v.coe_nonneg];linarith
  nlinarith [mul_le_mul_of_nonneg_right hh (abs_nonneg u)]

namespace BatchPath

def marked (d : BatchPath I n) (i : I) (r R : ℝ) (l : ℕ) : Set (I → ℝ) :=
  {x | ∃ j < l, roundLevel l R (j+1)/R^2 < d.spent i r (j+1) x ∨
    roundLevel l R (j+1)/(32*R) < |d.mean i r (j+1) x|}

theorem spent_meas (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) :
    Measurable (d.spent i r j) :=
  (batchAmount_meas (d.before j).old_meas _ _).comp (d.before j).history_meas

theorem mean_meas (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) :
    Measurable (d.mean i r j) :=
  (batchMean_meas (d.before j).old_meas _ _).comp (d.before j).history_meas

theorem marked_meas (d : BatchPath I n) (i : I) (r R : ℝ) (l : ℕ) :
    MeasurableSet (d.marked i r R l) := by
  unfold marked
  simp only [ofPred_exists]
  apply MeasurableSet.iUnion
  intro j
  by_cases hj : j < l
  · simp only [hj,true_and,ofPred_or]
    exact (measurableSet_lt measurable_const (d.spent_meas i r _)).union
      (measurableSet_lt measurable_const (continuous_abs.measurable.comp (d.mean_meas i r _)))
  · simp [hj]

theorem covered_cost (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2 < 1)
    (hR : 2 ≤ R) (l : ℕ) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hF : InRange R f) (S : I → Set (I → ℝ)) (ms : ∀ i, MeasurableSet (S i))
    (hs : ∀ i x, x ∈ S i → d.meter i r R l l x = 1) :
    (∫ z, ∑ i, (Prod.fst ⁻¹' S i).indicator
      (fun y => markWeight f (latentCoord i r s y)) z ∂PairReference I) ≤
    307230*roundWeight l R*priorEnergy f*n := by
  refine le_trans ?_ (d.charge_budget hrs hr hR l mf hf hF)
  refine integral_mono (integrable_finsetSum _ (fun i _ =>
    (latent_mark_int i hrs hf).indicator (measurable_fst (ms i))))
    (integrable_finsetSum _ (fun i _ => d.charged_int i hrs hR l l hf))
    (fun z => Finset.sum_le_sum fun i _ => ?_)
  rw [charged]
  by_cases h : z.1 ∈ S i
  · rw [Set.indicator_of_mem (show z ∈ Prod.fst ⁻¹' S i from h),hs i z.1 h,mul_one]
  · rw [Set.indicator_of_notMem (show z ∉ Prod.fst ⁻¹' S i from h)]
    exact mul_nonneg (markWeight_nonneg _ _) (d.meter_range i r hR _ _ _).1

/-- (markcost) for the union of the original two crossing events, before the last batch. -/
theorem mark_cost (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2 < 1)
    (hv : 1/2 ≤ (v:ℝ)) (hR : 2 ≤ R) (l : ℕ) (mg : Measurable g)
    (hg : MemLp g 2 (gaussianReal 0 v)) (hF : ∀ w, R < |w| → g w = 0) :
    let J := ∫ w, g w^2 ∂gaussianReal 0 v
    (∫ z, ∑ i, (Prod.fst ⁻¹' d.marked i r R l).indicator
      (fun y => g (latentVector v r s y i)^2+J) z ∂PairReference I) ≤
    307230*roundWeight l R*J*n := by
  have h := d.covered_cost hrs hr hR l (standardizedShift_meas v mg)
    (hg.comp_measurePreserving (standard_scale v)) (standardizedShift_support hv hF)
    (fun i => d.marked i r R l) (fun i => d.marked_meas i r R l)
    (fun i x => d.meter_marked i r hR l x)
  unfold markWeight at h
  rw [standardizedShift_energy mg v] at h
  exact h

end BatchPath

end
end V8.RealModel
