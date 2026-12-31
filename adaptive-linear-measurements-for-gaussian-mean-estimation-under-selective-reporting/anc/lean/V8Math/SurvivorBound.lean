import V8Math.PosteriorMean

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {B q M t : ℝ} {f : ℝ → ℝ}

/-- Conditions on an unmarked coordinate at the start of a batch. -/
structure Survives (B q M t : ℝ) : Prop where
  base : 2 ≤ B
  level : 0 ≤ q
  small : |M| ≤ 1
  limit : |M| ≤ q/(32*B)
  lower : 0 ≤ t
  upper : t ≤ 1/2

def InRange (B : ℝ) (f : ℝ → ℝ) := ∀ u, 2*B < |u| → f u = 0
def priorEnergy (f : ℝ → ℝ) := ∫ u, f u ^ 2 ∂standardG
def rangeWeight (B u : ℝ) := 1+u^2/B^2
def markWeight (f : ℝ → ℝ) (u : ℝ) := f u ^ 2 + priorEnergy f

theorem priorEnergy_nonneg (f : ℝ → ℝ) : 0 ≤ priorEnergy f := integral_nonneg fun _ => sq_nonneg _

theorem markWeight_nonneg (f : ℝ → ℝ) (u : ℝ) : 0 ≤ markWeight f u :=
  add_nonneg (sq_nonneg _) (priorEnergy_nonneg _)

theorem markWeight_meas (mf : Measurable f) : Measurable (markWeight f) := by
  unfold markWeight;fun_prop

theorem rangeWeight_meas (B : ℝ) : Measurable (rangeWeight B) := by
  unfold rangeWeight;fun_prop

theorem Survives.pos (h : Survives B q M t) : 0 < B := by linarith [h.base]

theorem Survives.ratio (h : Survives B q M t) {u : ℝ} (hu : |u| ≤ 2*B) :
    postRatio M t u ≤ 2*Real.exp (q/4) := by
  refine (postRatio_bound M h.lower h.upper u).trans ?_
  have ha := (le_div_iff₀ (by linarith [h.base] : 0 < 32*B)).mp h.limit
  rw [abs_mul]
  gcongr
  nlinarith [mul_le_mul_of_nonneg_left hu (abs_nonneg M),h.level]

theorem Survives.weight_bound (h : Survives B q M t) (hr : InRange B f) (u : ℝ) :
    f u^2 * rangeWeight B u * postRatio M t u ≤
      10*Real.exp (q/4)*f u^2 := by
  by_cases hu : |u| ≤ 2*B
  · have hb := h.pos
    have hw : rangeWeight B u ≤ 5 := by
      rw [rangeWeight,add_comm,← le_sub_iff_add_le,div_le_iff₀ (by positivity)]
      nlinarith [pow_le_pow_left₀ (abs_nonneg u) hu 2,sq_abs u]
    have hn : 0 ≤ rangeWeight B u := by unfold rangeWeight;positivity
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hw (sq_nonneg _)) (h.ratio hu)
      (postRatio_nonneg _ _ _) (by positivity)).trans_eq ?_
    ring
  · simp [hr _ (lt_of_not_ge hu)]

theorem Survives.energy_weight (h : Survives B q M t)
    (mf : Measurable f) (hf : MemLp f 2 standardG) (hr : InRange B f) :
    let g := fun u => f u^2 * rangeWeight B u
    Integrable (fun x => g (postSample M t x)) standardG ∧
    (∫ x, g (postSample M t x) ∂standardG) ≤ 10*Real.exp (q/4)*priorEnergy f := by
  intro g
  have mg : Measurable g := (mf.pow_const 2).mul (rangeWeight_meas _)
  have hl : t < 1 := by linarith [h.upper]
  have hi := hf.integrable_sq.const_mul (10*Real.exp (q/4))
  have hj : Integrable (fun u => g u * postRatio M t u) standardG := by
    apply hi.mono' (mg.mul (postRatio_meas M t)).aestronglyMeasurable
    refine ae_of_all _ fun u => ?_
    rw [Pi.mul_apply,Real.norm_of_nonneg (mul_nonneg (show 0 ≤ g u by unfold g rangeWeight;positivity)
      (postRatio_nonneg _ _ _))]
    exact h.weight_bound hr u
  refine ⟨(postSample_integrable M hl mg).mpr hj,?_⟩
  rw [(postRatio_law M hl).expect (postSample_meas M t) mg]
  refine (integral_mono hj hi (h.weight_bound hr)).trans_eq ?_
  rw [integral_const_mul]
  rfl

end
end V8.RealModel
