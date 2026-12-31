import V8Math.OrderMarginal

open MeasureTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 350000

namespace V8.RealModel.Ranks
noncomputable section

def densityPower (n j q : ℕ) : ℝ := ∫ x, x^q*density n j x ∂uniformCoin

theorem densityPower_one (n j : ℕ) (hj : j ≤ n) :
    densityPower n j 1 = ((j:ℝ)+1)/((n:ℝ)+2) := by
  have hc : ((n:ℝ)+1)*(n.choose j:ℝ) = ((n+1).choose (j+1):ℝ)*((j:ℝ)+1) := by
    exact_mod_cast Nat.add_one_mul_choose_eq n j
  have hstep (x : ℝ) : x^1*density n j x =
      (((j:ℝ)+1)/((n:ℝ)+2))*density (n+1) (j+1) x := by
    simp only [density,binWeight,Nat.add_sub_add_right,pow_succ]
    push_cast
    calc
      _ = ((n:ℝ)+1)*(n.choose j:ℝ)*(x^j*x)*(1-x)^(n-j) := by ring
      _ = _ := by
        rw [hc]
        have hN : (n:ℝ)+1+1 ≠ 0 := by positivity
        field_simp
        ring
  unfold densityPower
  simp_rw [hstep,integral_const_mul,density_mass _ (by omega : j+1 ≤ n+1),mul_one]

private theorem densityPower_integrable (n j q : ℕ) :
    Integrable (fun x => x^q*density n j x) uniformCoin := by
  apply Integrable.of_bound ((measurable_id'.pow_const q).mul (density_cont n j).measurable).aestronglyMeasurable
    ((n:ℝ)+1)
  filter_upwards [coin_interior] with x hx
  have h0 := (density_range (Ioo_subset_Icc_self hx) n j).1
  change ‖x^q*density n j x‖ ≤ (n:ℝ)+1
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (pow_nonneg hx.1.le _) h0)]
  exact (mul_le_mul_of_nonneg_right (pow_le_one₀ hx.1.le hx.2.le) h0).trans
    (by simpa only [one_mul] using (density_range (Ioo_subset_Icc_self hx) n j).2)

theorem densityPower_bounds (n j q : ℕ) (hj : j ≤ n) (hq : 0 < q) :
    densityPower n j q ∈ Icc 0 (((j:ℝ)+1)/((n:ℝ)+2)) := by
  rw [← densityPower_one n j hj]
  unfold densityPower
  refine ⟨integral_nonneg_of_ae ?_,
    integral_mono_ae (densityPower_integrable _ _ _) (densityPower_integrable _ _ _) ?_⟩
  · filter_upwards [coin_interior] with x hx
    exact mul_nonneg (pow_nonneg hx.1.le _) (density_range (Ioo_subset_Icc_self hx) n j).1
  · filter_upwards [coin_interior] with x hx
    rw [pow_one]
    exact mul_le_mul_of_nonneg_right (pow_le_of_le_one hx.1.le hx.2.le hq.ne')
      (density_range (Ioo_subset_Icc_self hx) n j).1

end
end V8.RealModel.Ranks
