import V8Math.ShortInterval

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {f d : ℝ → ℝ}

theorem short_interval_dirichlet {a : ℝ}
    (hd : ∀ t, HasDerivAt f (d t) t) (hc : Continuous d)
    (hl : f a = 0) (hr : f (a+π/2) = 0) :
    4*(∫ t in a..a+π/2, f t ^ 2) ≤ ∫ t in a..a+π/2, d t ^ 2 := by
  have h : Continuous (fun k : ℝ => k^2*(∫ t in a..a+π/2, f t ^ 2)) := by fun_prop
  rw [show (4:ℝ) = 2^2 by norm_num]
  apply le_of_tendsto (h.continuousWithinAt (x := (2:ℝ)) (s := Iio 2))
  filter_upwards [Ico_mem_nhdsLT (by norm_num : (0:ℝ)<2)] with k hk
  exact short_interval_bound hk hd hc hl hr

theorem antiperiodic_zero (hf : Continuous f) (ha : ∀ x, f (x+π/2) = -f x) :
    ∃ a, f a = 0 := by
  have hp : (0:ℝ) ≤ π/2 := by positivity
  have he : f (π/2) = -f 0 := by simpa using ha 0
  rcases le_total (f 0) 0 with hl|hr
  · obtain ⟨a,_,h⟩ := intermediate_value_Icc hp hf.continuousOn
      (show (0:ℝ) ∈ Icc (f 0) (f (π/2)) from ⟨hl,by linarith⟩)
    exact ⟨a,h⟩
  · obtain ⟨a,_,h⟩ := intermediate_value_Icc' hp hf.continuousOn
      (show (0:ℝ) ∈ Icc (f (π/2)) (f 0) from ⟨by linarith,hr⟩)
    exact ⟨a,h⟩

theorem antiperiodic_energy (hd : ∀ t, HasDerivAt f (d t) t) (hc : Continuous d)
    (ha : ∀ x, f (x+π/2) = -f x) :
    4*(∫ t in (0:ℝ)..π/2, f t ^ 2) ≤ ∫ t in (0:ℝ)..π/2, d t ^ 2 := by
  have hf : Continuous f := continuous_iff_continuousAt.mpr fun t => (hd t).continuousAt
  obtain ⟨a,he⟩ := antiperiodic_zero hf ha
  have h := short_interval_dirichlet hd hc he (by rw [ha,he,neg_zero])
  have hp : Function.Periodic (fun t => f t ^ 2) (π/2) :=
    fun x => by simp only [ha,neg_sq]
  have hp' : Function.Periodic (fun t => d t ^ 2) (π/2) := by
    intro x
    have h1 := (hd (x+π/2)).comp x ((hasDerivAt_id' x).add_const (π/2))
    have h2 : HasDerivAt (fun t => -f t) (d (x+π/2)) x := by
      simpa only [Function.comp_def,ha,mul_one] using h1
    dsimp only
    rw [h2.unique (hd x).neg,neg_sq]
  rwa [hp.intervalIntegral_add_eq a 0,hp'.intervalIntegral_add_eq a 0,zero_add] at h

end
end V8.RealModel
