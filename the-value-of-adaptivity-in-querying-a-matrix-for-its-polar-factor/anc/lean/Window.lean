import Projectors
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Positivity
open MeasureTheory Filter Topology Set
namespace Polar
noncomputable section

/-- Dimension-dependent probability spaces. D and E are squared projection
error and trace-norm perturbation divided by dimension, respectively.
C is the empirical cutoff, W the normalized count about the *fixed* c. -/
theorem window_in_probability {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : ∀ n, Measure (Ω n)) (D E C : ∀ n, Ω n → ℝ)
    (W : ℝ → ∀ n, Ω n → ℝ) (c : ℝ)
    (error : ∀ t : ℝ, 0 < t → Tendsto (fun n => μ n {w | t ≤ E n w}) atTop (𝓝 0))
    (cut : ∀ t : ℝ, 0 < t → Tendsto (fun n => μ n {w | t ≤ |C n w-c|}) atTop (𝓝 0))
    (mass : ∀ t : ℝ, 0 < t → ∃ η : ℝ, 0 < η ∧
      Tendsto (fun n => μ n {w | t ≤ W (2*η) n w}) atTop (𝓝 0))
    (bound : ∀ η : ℝ, 0 < η → ∀ n w, |C n w-c| < η →
      η * D n w ≤ E n w + η * W (2*η) n w) :
    ∀ t : ℝ, 0 < t → Tendsto (fun n => μ n {w | t ≤ D n w}) atTop (𝓝 0) := by
  intro t ht
  obtain ⟨η,hη,hW⟩ := mass (t/2) (by positivity)
  have h := ((cut η hη).add (error (η*(t/2)) (by positivity))).add hW
  rw [zero_add,zero_add] at h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    (fun _ => bot_le) ?_
  intro n
  let A := {w | η ≤ |C n w-c|}
  let B := {w | η*(t/2) ≤ E n w}
  let F := {w | t/2 ≤ W (2*η) n w}
  have hs : {w | t ≤ D n w} ⊆ (A ∪ B) ∪ F := by
    intro w hw
    simp only [A,B,F,mem_union,mem_ofPred_eq] at hw ⊢
    by_contra! bad
    have hb := bound η hη n w bad.1.1
    linarith only [hb,bad.1.2,mul_lt_mul_of_pos_left bad.2 hη,
      mul_le_mul_of_nonneg_left hw hη.le]
  exact (measure_mono hs).trans ((measure_union_le _ _).trans
    (add_le_add_left (measure_union_le _ _) _))

open Matrix Finset in
theorem fixed_window {I : Type*} [Fintype I] [DecidableEq I]
    {a b r s : I → ℝ} {c e η c₀ p : ℝ}
    (ref : Selects b r c) (alt : Selects a s e) (he : 0 < η)
    {U V : Matrix I I ℝ} (hu : U*Uᵀ = 1) (hv : V*Vᵀ = 1) (hv' : Vᵀ*V = 1)
    (d : I → ℝ)
    (dec : diagonal b + U * diagonal d * Uᵀ = V * diagonal a * Vᵀ)
    (rank : (diagonal r).trace = (V * diagonal s * Vᵀ).trace)
    (hp : 0 < p) (close : |c-c₀| < η) :
    η * (gapSq (diagonal r) (V * diagonal s * Vᵀ) / p) ≤ (∑ i, |d i|) / p +
      η * ((∑ i, (if |b i-c₀| < 2*η then (1:ℝ) else 0))/p) := by
  rw [← mul_div_assoc,← mul_div_assoc,← add_div]
  apply div_le_div_of_nonneg_right _ hp.le
  refine (selected_stability ref alt he hu hv hv' d dec rank).trans ?_
  apply add_le_add le_rfl
  apply mul_le_mul_of_nonneg_left _ he.le
  apply Finset.sum_le_sum
  intro i _
  split
  · rename_i h
    rw [ite_eq_left (show |b i-c₀| < 2*η by linarith [abs_sub_le (b i) c c₀])]
  · split <;> norm_num

end
end Polar

#print axioms Polar.window_in_probability
#print axioms Polar.fixed_window
