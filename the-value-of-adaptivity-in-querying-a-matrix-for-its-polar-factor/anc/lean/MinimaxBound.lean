import SpectralClass
open MeasureTheory Real Filter Topology
namespace Polar
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]

omit [IsProbabilityMeasure ν] in
lemma risk_interval {n : ℕ} (S : Set (Input n)) (k : ℕ) :
    risk ν S k ∈ Set.Icc (0:ℝ) 1 := by
  have h : 0 ∈ retention ν S k := Set.mem_insert _ _
  have u : ∀ c ∈ retention ν S k, c ≤ 1 := by
    rintro c (rfl|⟨hc,_⟩)
    · exact zero_le_one
    · exact hc.2
  have h0 := le_csSup (show BddAbove (retention ν S k) from ⟨1,fun _ => u _⟩) h
  have h1 := csSup_le (show (retention ν S k).Nonempty from ⟨0,h⟩) (fun _ => u _)
  unfold risk
  exact ⟨by linarith,by linarith⟩

def budget (u : ℝ) (n : ℕ) := ⌊u * dim n ^ 2⌋₊

lemma budget_le {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    √(budget u n : ℝ)/dim n ≤ √u := by
  rw [div_le_iff₀ (dim_pos n)]
  have h := Real.sqrt_le_sqrt (Nat.floor_le (show 0 ≤ u * dim n ^ 2 by positivity))
  rw [Real.sqrt_mul hu,Real.sqrt_sq (dim_pos n).le] at h
  exact h

def riskAt (u ε : ℝ) (n : ℕ) := risk ν (scaledClass n ε) (budget u n)

theorem dimension_ceiling {u ε : ℝ} (hu : 0 ≤ u) (he : 0 < ε) :
    1 - √u / alpha ≤ liminf (riskAt ν u ε) atTop := by
  have ub : IsBoundedUnder (· ≤ ·) atTop (riskAt ν u ε) :=
    ⟨1,show ∀ᶠ n : ℕ in atTop, riskAt ν u ε n ≤ 1 from Eventually.of_forall fun n : ℕ => (risk_interval ν (scaledClass n ε) (budget u n)).2⟩
  have lb : IsBoundedUnder (· ≥ ·) atTop (riskAt ν u ε) :=
    ⟨0,show ∀ᶠ n : ℕ in atTop, 0 ≤ riskAt ν u ε n from Eventually.of_forall fun n : ℕ => (risk_interval ν (scaledClass n ε) (budget u n)).1⟩
  apply (le_liminf_iff ub.isCoboundedUnder_ge lb).mpr
  intro r hr
  have hp := alpha_pos
  have h : √u < (1-r)*alpha := (div_lt_iff₀ hp).mp (by linarith)
  let η := ((1-r)*alpha - √u)/4
  have hη : 0 < η := by unfold η; linarith
  have hw : √u + 2*η < (1-r)*alpha := by unfold η;linarith
  have hl : Tendsto (fun n => ∫ x, nucMean x ∂ensemble n) atTop (𝓝 alpha) :=
    gaussian_nuclear_mean
  have ht : ∀ᶠ n in atTop, Exceptional (scaledClass n ε) (η^2) :=
    typical_class he _ (by positivity)
  filter_upwards [ht,hl.eventually (lt_mem_nhds hp),
    (hl.const_mul (1-r)).eventually (lt_mem_nhds hw)] with n hn hm hc
  have hc' : √u + 2*η < (1-r)*(∫ x, nucMean x ∂ensemble n) := hc
  have hb := (finite_minimax ν _ (budget u n) hη hn).trans
    (add_le_add_left (budget_le hu n) (2*η))
  have hs := lt_of_le_of_lt hb hc'
  unfold riskAt
  linarith only [lt_of_mul_lt_mul_right hs (le_of_lt hm)]

theorem gaussian_barrier {u : ℝ} (hu : 0 ≤ u) :
    1 - √u/alpha ≤ liminf (fun ε => liminf (riskAt ν u ε) atTop) (𝓝[>] 0) := by
  have upper (ε : ℝ) : liminf (riskAt ν u ε) atTop ≤ 1 := by
    have ub : IsBoundedUnder (· ≤ ·) atTop (riskAt ν u ε) :=
      ⟨1,show ∀ᶠ n : ℕ in atTop, riskAt ν u ε n ≤ 1 from Eventually.of_forall fun n : ℕ => (risk_interval ν (scaledClass n ε) (budget u n)).2⟩
    have lb : IsBoundedUnder (· ≥ ·) atTop (riskAt ν u ε) :=
      ⟨0,show ∀ᶠ n : ℕ in atTop, 0 ≤ riskAt ν u ε n from Eventually.of_forall fun n : ℕ => (risk_interval ν (scaledClass n ε) (budget u n)).1⟩
    exact (liminf_le_limsup ub lb).trans (limsup_le_of_le lb.isCoboundedUnder_le
      (Eventually.of_forall fun n : ℕ => (risk_interval ν (scaledClass n ε) (budget u n)).2))
  exact le_liminf_of_le (isCoboundedUnder_ge_of_le _ upper)
    (by filter_upwards [self_mem_nhdsWithin] with ε h; exact dimension_ceiling ν hu h)

end
end Polar

#print axioms Polar.risk_interval
#print axioms Polar.budget_le
#print axioms Polar.dimension_ceiling
#print axioms Polar.gaussian_barrier
