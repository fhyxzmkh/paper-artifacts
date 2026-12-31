import V8Math.GroupCross
import V8Math.CapIdentity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def groupRead (p : Group3) :=
  (groupU p, if |groupU p| ≤ 1/2 then p.2.2 else p.1)

def groupOutput (a : ℝ × ℝ) :=
  if |a.1| ≤ 1/2 then capScore 4 a.1 + capScore 2 a.2
  else capScore 2 a.2 + capScore 2 (√2*a.1-a.2)

theorem groupRead_meas : Measurable groupRead := by
  have hu : Measurable groupU := by unfold groupU; fun_prop
  exact hu.prodMk (Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hu)
    measurable_const) measurable_snd.snd measurable_fst)

theorem groupOutput_meas : Measurable groupOutput := by
  have h (n : ℕ) := (capScore_continuous n).measurable
  unfold groupOutput
  apply Measurable.ite (measurableSet_le continuous_fst.abs.measurable measurable_const) <;> fun_prop

theorem groupT_observable (p : Group3) : groupOutput (groupRead p) = groupT p := by
  have he : √2*groupU p-p.1 = p.2.1 := by
    rw [groupU,mul_div_cancel₀ _ (by positivity)]
    ring
  by_cases h : |groupU p| ≤ 1/2 <;> simp only [groupOutput,groupRead,groupT,h,ite_true,ite_false,he]

theorem groupT_actual {n : ℕ} (y : CapSite n → ℝ) (j : Fin 8) :
    blockT y j = groupT (blockZ y j 0,blockZ y j 1,blockZ y j 2) := rfl

theorem switchT_test (v : ℝ) (f : ℝ × ℝ → ℝ) :
    (∫ p : ℝ × ℝ, (capH v p.1+capScore 2 p.2-switchT v p)*
      f (groupRead (turnPair (v,p))) ∂planeG) = 0 := by
  by_cases hv : |v| ≤ 1/2
  · have he (p : ℝ × ℝ) : (capH v p.1+capScore 2 p.2-switchT v p)*
        f (groupRead (turnPair (v,p))) = (capH v p.1-capScore 4 v)*f (v,p.2) := by
      rw [groupRead,groupU_turnPair]
      simp only [turnPair,switchT,ite_eq_left hv]
      ring
    simp_rw [he]
    rw [integral_prod_mul (fun x => capH v x-capScore 4 v) (fun y => f (v,y)),
      integral_sub (capH_four_lp v).integrable (integrable_const _),
      capH_mean,integral_const,probReal_univ,one_smul,sub_self,zero_mul]
  · have he (p : ℝ × ℝ) : (capH v p.1+capScore 2 p.2-switchT v p)*
        f (groupRead (turnPair (v,p))) = f (v,(v+p.1)/√2)*capScore 2 p.2 := by
      rw [groupRead,groupU_turnPair]
      simp only [turnPair,switchT,ite_eq_right hv]
      ring
    simp_rw [he]
    rw [integral_prod_mul (fun x => f (v,(v+x)/√2)) (capScore 2),capScore_mean,mul_zero]

/-- The defining test-function identity for the two observed standardized sums. -/
theorem groupT_conditional {f : ℝ × ℝ → ℝ} (mf : Measurable f) (hf : UniformBound f) :
    (∫ p, (groupFull p-groupT p)*f (groupRead p) ∂groupG) = 0 := by
  have hm : Measurable groupFull := by
    have h := (capScore_continuous 2).measurable
    unfold groupFull
    fun_prop
  have hi : Integrable (fun p => (groupFull p-groupT p)*f (groupRead p)) groupG :=
    (hf.comp groupRead).mul_integrable (mf.comp groupRead_meas)
      (groupFull_lp.integrable.sub' groupT_lp.integrable)
  have hj : Integrable (fun p : Group3 => (capH p.1 p.2.1+capScore 2 p.2.2-switchT p.1 p.2)*
      f (groupRead (turnPair p))) groupG := by
    simpa only [Function.comp_def,groupFull_rotate,groupT_rotate] using
      turnPair_preserving.integrable_comp_of_integrable hi
  rw [preserved_integral (f := fun p => (groupFull p-groupT p)*f (groupRead p))
    turnPair_preserving ((hm.sub groupT_meas).mul (mf.comp groupRead_meas))]
  simp_rw [groupFull_rotate,groupT_rotate]
  rw [integral_prod _ hj]
  simp_rw [fun v => switchT_test v f,integral_zero]

end
end V8.RealModel
