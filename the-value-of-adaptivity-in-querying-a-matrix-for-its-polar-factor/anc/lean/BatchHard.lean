import WhiteCapture
import SeedBudget
open MeasureTheory ProbabilityTheory Matrix Real Finset InnerProductSpace Filter Topology
namespace Polar
noncomputable section
variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "Mat" => Matrix J J ℝ
local notation "V" => Ambient n
local notation "μG" => stdGaussian (Ambient n)

def fixedCoeff (B : ℕ) := 1 - (barrier B 0)^2/2

theorem deficit_limit (B : ℕ) {u : ℝ} (hu : 0 < u) :
    Tendsto (fun m => √u * deficit B u m) atTop (𝓝 (√u * fixedCoeff B)) := by
  have ht : Tendsto dim atTop atTop :=
    tendsto_atTop_mono (fun n => le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have e : Tendsto (fun n => (dim n*u)⁻¹) atTop (𝓝 0) := (ht.atTop_mul_const hu).inv_tendsto_atTop
  have f : Tendsto (fun n => quarter (dim n*u)⁻¹) atTop (𝓝 0) := by
    simpa [quarter] using e.sqrt.sqrt
  exact (barrier_limit B f).const_mul _

theorem fixed_strict (B : ℕ) : fixedCoeff B < 1 := by
  have h := barrier_pos B
  unfold fixedCoeff
  nlinarith

/-- Every randomized policy with B batches has a hard input. The padded
horizon and the seed space can vary arbitrarily with dimension. -/
theorem batch_hard_input (B : ℕ) {u ε c : ℝ} (hu : 0 < u) (he : 0 < ε)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (gap : √u * fixedCoeff B < c * alpha) :
    ∀ᶠ m : ℕ in atTop, ∀ (k : ℕ) (Ξ : Type*) [MeasurableSpace Ξ] (ν : Measure Ξ)
      [IsProbabilityMeasure ν] (P : RawPolicy m k Ξ),
      (∀ w, batched (P.query w) k B u) →
      ∃ x ∈ scaledClass m ε, 1 - c < rawRegret ν P x := by
  let η := (c*alpha - √u * fixedCoeff B)/4
  have hη : 0 < η := by unfold η; linarith
  have hw : √u * fixedCoeff B + 2*η < c*alpha := by unfold η; linarith
  have ht : ∀ᶠ m in atTop, Exceptional (scaledClass m ε) (η^2) :=
    typical_class he _ (by positivity)
  have hs := ((deficit_limit B hu).add_const (2*η)).eventually_lt
    (gaussian_nuclear_mean.const_mul c) hw
  filter_upwards [ht,hs] with m hm hmean
  intro k Ξ _ ν _ P batches
  have prior : (∫ x, avg ν (liftRaw P) x ∂ensemble m) ≤ √u*deficit B u m :=
    seed_bound ν (liftRaw P) (fun w => rule_capture hu (corrected_batched (batches w))
      (P.measurable w) (P.contract w))
  by_contra! h
  have wins : ∀ x ∈ scaledClass m ε, c * nucMean x ≤ avg ν (liftRaw P) x := by
    intro x hx
    have hl := h x hx
    rw [raw_expected] at hl
    exact (le_div_iff₀ hx.1).mp (by linarith)
  exact (not_le_of_gt hmean) (transfer_seed ν (liftRaw P) _ prior hc hη hm wins)

end
end Polar

#print axioms Polar.deficit_limit
#print axioms Polar.fixed_strict
#print axioms Polar.batch_hard_input
