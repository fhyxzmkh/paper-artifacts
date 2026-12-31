import V8Math.TravelSet

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem travel_ramp {a b : ℝ} (h : a ≤ b) :
    (∫ t in Ico a b, b-t) = (b-a)^2/2 ∧
    (∫ t in Ico a b, t-a) = (a-b)^2/2 := by
  have hi : IntegrableOn (fun t : ℝ => t) (Ico a b) :=
    continuous_id.integrableOn_Icc.mono_set Ico_subset_Icc_self
  have hc (z : ℝ) : IntegrableOn (fun _ : ℝ => z) (Ico a b) :=
    continuous_const.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rw [integral_sub (hc _) hi,integral_sub hi (hc _),setIntegral_const,setIntegral_const,
    smul_eq_mul,smul_eq_mul,Real.volume_real_Ico_of_le h,integral_Ico_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le h,integral_id]
  constructor <;> ring

theorem travel_horizontal {T : ℝ → ℝ} (ht : Monotone T) (hc : Continuous T) (x : ℝ) :
    (T x-x)^2/2 ≤ ∫ t, travelCost T (x,t) := by
  have hi (a b : ℝ) : IntegrableOn (fun t => |T t-t|) (Ico a b) :=
    (hc.sub continuous_id).abs.integrableOn_Icc.mono_set Ico_subset_Icc_self
  rcases le_total x (T x) with hx|hx
  · have he : (fun t => travelCost T (x,t)) =
        (Ico x (T x)).indicator (fun t => |T t-t|) := by
      funext t
      have hn : ¬ (T x ≤ t ∧ t < x) := by intro h; exact h.2.not_ge (hx.trans h.1)
      simp [travelCost,indicator,travel,hn]
    rw [he,integral_indicator measurableSet_Ico,← (travel_ramp hx).1]
    refine setIntegral_mono_on ((continuous_const.sub continuous_id).integrableOn_Icc.mono_set
      Ico_subset_Icc_self) (hi _ _) measurableSet_Ico (fun t h => ?_)
    exact (sub_le_sub (ht h.1) (le_refl t)).trans (le_abs_self _)
  · have he : (fun t => travelCost T (x,t)) =
        (Ico (T x) x).indicator (fun t => |T t-t|) := by
      funext t
      have hn : ¬ (x ≤ t ∧ t < T x) := by intro h; exact h.2.not_ge (hx.trans h.1)
      simp [travelCost,indicator,travel,hn]
    rw [he,integral_indicator measurableSet_Ico,← (travel_ramp hx).2]
    refine setIntegral_mono_on ((continuous_id.sub continuous_const).integrableOn_Icc.mono_set
      Ico_subset_Icc_self) (hi _ _) measurableSet_Ico (fun t h => ?_)
    rw [abs_sub_comm]
    exact (sub_le_sub (le_refl t) (ht h.2.le)).trans (le_abs_self _)

end
end V8.RealModel
