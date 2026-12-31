import V8Math.QuadAffine

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℝ} {x y : ℝ} {j : ℕ}

theorem quad_divide (hi : Integrable f standardG) (x : ℝ) :
    (∫ a, f a ∂standardG) =
    (∫ a in Iic x, f a ∂standardG)+(∫ a in Ioi x, f a ∂standardG) := by
  have he := integral_add_compl (s := Iic x) measurableSet_Iic hi
  rwa [compl_Iic,eq_comm] at he

theorem quad_break (hi : Integrable f standardG) (h : x ≤ y) :
    (∫ a in Ioi x, f a ∂standardG) =
    (∫ a in Ioc x y, f a ∂standardG)+(∫ a in Ioi y, f a ∂standardG) := by
  rw [← setIntegral_union (Ioc_disjoint_Ioi le_rfl) measurableSet_Ioi
    hi.integrableOn hi.integrableOn,Ioc_union_Ioi_eq_Ioi h]

theorem quad_span (hj : j = 1 ∨ j = 2) (a b : ℝ) (h : x ≤ y) :
    (∫ u in Ioc x y, (a*u+b)^j ∂standardG) = quadSpan j a b x y := by
  have he := quad_break (quad_affine_int hj a b) h
  rw [quad_tail hj,quad_tail hj] at he
  exact eq_sub_of_add_eq he.symm

theorem quad_below (hj : j = 1 ∨ j = 2) (a b x : ℝ) :
    (∫ u in Iic x, (a*u+b)^j ∂standardG) = quadFull j a b-quadTail j a b x := by
  have he := quad_divide (quad_affine_int hj a b) x
  rw [quad_full hj,quad_tail hj] at he
  exact eq_sub_of_add_eq he.symm

theorem quad_scale {S : Set ℝ} {g : ℝ → ℝ} (hs : MeasurableSet S) {c : ℝ}
    (he : ∀ u ∈ S, u ≠ 0 → f u = g u*c) :
    (∫ u in S, f u ∂standardG) = (∫ u in S, g u ∂standardG)*c := by
  rw [← integral_mul_const]
  refine setIntegral_congr_ae hs ?_
  filter_upwards [normal_avoid 0] with u hu using fun h => he u h hu

theorem quad_even {F : ℝ → ℝ} (hf : Measurable F) (hi : Integrable F standardG)
    (he : ∀ u, F (-u) = F u) :
    (∫ u, F u ∂standardG) = 2*(∫ u in Ioi 0, F u ∂standardG) := by
  rw [quad_divide hi 0,two_mul]
  congr 1
  rw [← integral_indicator measurableSet_Iic,← integral_indicator measurableSet_Ioi,
    preserved_integral standardG_neg_preserve (hf.indicator measurableSet_Iic)]
  apply integral_congr_ae
  filter_upwards [normal_avoid 0] with u hu
  change (Iic (0:ℝ)).indicator F (-u) = _
  rcases lt_or_gt_of_ne hu with h|h
  · simp [indicator,h.not_ge,h.not_gt]
  simp [indicator,h,he,h.le]

end
end V8.RealModel
