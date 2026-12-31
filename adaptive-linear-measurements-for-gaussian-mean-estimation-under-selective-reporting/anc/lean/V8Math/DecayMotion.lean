import V8Math.DecayShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem motion_lip {f g : ℝ → ℝ} {K : ℝ}
    (h : ∀ t, HasDerivAt f (g t) t) (hb : ∀ t, |t| ≤ 2 → |g t| ≤ K)
    {t u : ℝ} (ht : |t| ≤ 2) (hu : |u| ≤ 2) : |f t-f u| ≤ K * |t-u| := by
  have ho (x y : ℝ) (hx : |x| ≤ 2) (hy : |y| ≤ 2) (hxy : x ≤ y) :
      |f y-f x| ≤ K * |y-x| := by
    have he := norm_image_sub_le_of_norm_deriv_right_le_segment (a := x) (b := y) (C := K)
      (fun w _ => (h w).continuousAt.continuousWithinAt)
      (fun w _ => (h w).hasDerivWithinAt) (by
        intro w hw
        rw [Real.norm_eq_abs]
        apply hb
        exact abs_le.mpr ⟨(abs_le.mp hx).1.trans hw.1, hw.2.le.trans (abs_le.mp hy).2⟩)
      y (right_mem_Icc.mpr hxy)
    rwa [Real.norm_eq_abs,← abs_of_nonneg (sub_nonneg.mpr hxy)] at he
  rcases le_total u t with hut|hut
  · exact ho u t hu ht hut
  rw [abs_sub_comm,abs_sub_comm t]
  exact ho t u ht hu hut

theorem motion_field {F G : ℝ → ℝ → ℝ} {a K : ℝ} (ha : |a| ≤ 1)
    (m : ∀ t, Measurable (F t)) (mg : Measurable (G a))
    (hd : ∀ x t, HasDerivAt (fun u => F u x) (G t x) t)
    (hi : Integrable (F a)) (hg : ∀ t, |t| ≤ 2 → DecayBound K (G t)) :
    PathField a F (G a) volume := by
  apply path_extend m mg (ae_of_all _ fun x => hd x a) hi (falling_exp_int.const_mul K)
  have hh (y : ℝ) (hy : y ∈ pathNear a) : |y| ≤ 2 := by
    rw [abs_le]
    constructor <;> linarith [(abs_le.mp ha).1,(abs_le.mp ha).2,hy.1,hy.2]
  intro x t ht u hu
  exact motion_lip (hd x) (fun z hz => hg z hz x) (hh t ht) (hh u hu)

end
end V8.RealModel
