import V8Math.BinomialComparison

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℂ} {s : ℝ} {j k : ℕ}

def PowerEnvelope (f : ℝ → ℂ) (s : ℝ) : Prop :=
  ∀ x ∈ Icc (0:ℝ) 1, avgMagnitude f x ≤ s*x*√(0.02+0.98*x)

theorem avgMagnitude_nonneg (f : ℝ → ℂ) (x : ℝ) : 0 ≤ avgMagnitude f x :=
  Real.sqrt_nonneg _

theorem index_fraction (hk : 0 < k) (hjk : j ≤ k) : (j:ℝ)/k ∈ Icc (0:ℝ) 1 :=
  ⟨by positivity,(div_le_one (by positivity : (0:ℝ) < k)).mpr (by exact_mod_cast hjk)⟩

theorem PowerEnvelope.weaken (h : PowerEnvelope f s) (hs : 0 ≤ s)
    {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) : avgMagnitude f x ≤ s*x := by
  have hl : 0 ≤ x := hx.1
  have hu : x ≤ 1 := hx.2
  exact (h x hx).trans (mul_le_of_le_one_right (by positivity)
    (Real.sqrt_le_iff.mpr ⟨zero_le_one,by nlinarith⟩))

theorem powerEstimate_basic (hk : 2 ≤ k) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) (hs : 0 ≤ s) (hu : 2.72*s < 1)
    (h : PowerEnvelope f s) :
    capD f k ≤ k*avgMagnitude f (1/k) + 2*s^2/(1-2.72*s) := by
  have hb := seriesTerm_bound (by decide : 0 < 2) hk hs hu
  rw [seriesTerm_two] at hb
  refine (cap_integer hk hf hm).trans (add_le_add le_rfl (le_trans ?_ hb))
  apply Finset.sum_le_sum
  intro j hj
  exact binomial_basic (by omega : 0 < k) (avgMagnitude_nonneg _ _)
    (h.weaken hs (index_fraction (by omega) (Finset.mem_Icc.mp hj).2))

theorem powerEstimate_two (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) (hs : 0 ≤ s) (h : PowerEnvelope f s) :
    capD f 2 ≤ 2*avgMagnitude f (1/2) + s^2 := by
  have hi := cap_integer (le_refl 2) hf hm
  norm_num at hi
  have ha := h.weaken hs (show (1:ℝ) ∈ Icc 0 1 by simp)
  rw [mul_one] at ha
  refine hi.trans ?_
  exact add_le_add le_rfl (pow_le_pow_left₀ (avgMagnitude_nonneg _ _) ha 2)

theorem powerEstimate_sharp (hk : 3 ≤ k) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) (hs : 0 ≤ s) (hu : 2.72*(0.67*s) < 1)
    (h : PowerEnvelope f s) :
    capD f k ≤ k*avgMagnitude f (1/k) + (0.92*s^2 + 4.5*(0.67*s)^3/(1-2.72*(0.67*s))) := by
  have hb := seriesTerm_bound (by decide : 0 < 3) hk (by positivity) hu
  rw [seriesTerm_three] at hb
  refine (cap_integer (by omega : 2 ≤ k) hf hm).trans (add_le_add le_rfl ?_)
  rw [← Finset.Ico_add_one_right_eq_Icc,
    Finset.sum_eq_sum_Ico_succ_bot (show 2 < k+1 by omega), Finset.Ico_add_one_right_eq_Icc]
  apply add_le_add
  · have h2 := h _ (index_fraction (by omega : 0 < k) (by omega : 2 ≤ k))
    push_cast at h2 ⊢
    exact binomial_second hk (avgMagnitude_nonneg _ _) h2
  · refine le_trans ?_ hb
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨hl,hr⟩ := Finset.mem_Icc.mp hj
    exact binomial_sharp hl hr hs (avgMagnitude_nonneg _ _) (h _ (index_fraction (by omega) hr))

end
end V8.RealModel
