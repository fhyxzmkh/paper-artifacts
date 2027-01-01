import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
namespace Dropout

/-- All observations are normalized: scaled bias and bits per coordinate.
    Protocols may have different types at different problem sizes. -/
theorem sublinear_criterion {Policy : ℕ → Type*}
    (ρ : ℕ → ℝ) (cost bias : (s : ℕ) → Policy s → ℝ)
    (risk : ℝ → (s : ℕ) → Policy s → Prop)
    (hρ : ∀ s, 0 ≤ ρ s)
    (mid : ∀ s, Policy s) (C₀ : ℝ) (hC : 0 < C₀)
    (mr : ∀ s, risk C₀ s (mid s))
    (mb : ∀ s, |bias s (mid s)| ≤ ρ s/2)
    (mc : ∀ s, cost s (mid s) = 0)
    (converse : ∀ C : ℝ, 0 < C → ∀ η : ℝ, 0 < η →
      ∃ δ c : ℝ, 0 < δ ∧ 0 < c ∧ ∀ᶠ s in atTop, ∀ p : Policy s,
        η ≤ ρ s → risk C s p → |bias s p| ≤ δ → c ≤ cost s p) :
    (∃ C : ℝ, 0 < C ∧ ∃ p : ∀ s, Policy s, (∀ s, risk C s (p s)) ∧
      Tendsto (fun s => bias s (p s)) atTop (nhds 0) ∧
      Tendsto (fun s => cost s (p s)) atTop (nhds 0)) ↔
      Tendsto ρ atTop (nhds 0) := by
  constructor
  · rintro ⟨C,hc,p,hr,hb,hl⟩
    apply Metric.tendsto_nhds.mpr
    intro η hη
    obtain ⟨δ,c,hδ,hc',ht⟩ := converse C hc η hη
    filter_upwards [ht,Metric.tendsto_nhds.mp hb δ hδ,Metric.tendsto_nhds.mp hl c hc']
      with s hx hy hz
    simp only [Real.dist_eq,sub_zero] at hy hz ⊢
    rw [abs_of_nonneg (hρ s)]
    exact lt_of_not_ge fun he =>
      (not_lt.mpr (hx (p s) he (hr s) hy.le)) (lt_of_le_of_lt (le_abs_self _) hz)
  · intro h
    refine ⟨C₀,hC,mid,mr,Metric.tendsto_nhds.mpr ?_,?_⟩
    · intro ε he
      filter_upwards [Metric.tendsto_nhds.mp h ε he] with s hs
      simp only [Real.dist_eq,sub_zero] at hs ⊢
      linarith [mb s, le_abs_self (ρ s)]
    · simp_rw [mc]
      exact tendsto_const_nhds

/-- Scaling the midpoint estimate from a per-coordinate absolute bound. -/
theorem midpoint_columns (I : Finset ℕ) (b : ℕ → ℝ) (s ρ : ℝ)
    (hs : 0 < s) (h : ∀ i ∈ I, |b i| ≤ ρ/(2*s)) :
    s * (∑ i ∈ I, |b i|) ≤ I.card * (ρ/2) := by
  rw [mul_sum]
  calc
    _ ≤ ∑ _i ∈ I, ρ/2 := by
      apply sum_le_sum
      intro i hi
      have hh := (le_div_iff₀ (by positivity : 0 < 2*s)).mp (h i hi)
      linarith
    _ = _ := by rw [sum_const,nsmul_eq_mul]

end Dropout

#print axioms Dropout.sublinear_criterion
#print axioms Dropout.midpoint_columns
