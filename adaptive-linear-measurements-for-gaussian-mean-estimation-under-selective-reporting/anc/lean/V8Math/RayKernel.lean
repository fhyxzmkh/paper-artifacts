import V8Math.EdgeEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rayKernel (a c x : ℝ) := exp (-a*|x-c|)

theorem rayKernel_mass {a : ℝ} (ha : 0 < a) (c : ℝ) :
    Integrable (rayKernel a c) ∧ (∫ x, rayKernel a c x) = 2/a := by
  have hl : EqOn (rayKernel a c) (fun x => exp (-(a*c))*exp (a*x)) (Iic c) := by
    intro x h
    dsimp only
    rw [rayKernel,abs_of_nonpos (sub_nonpos.mpr h),← exp_add]
    congr 1
    ring
  have hu : EqOn (rayKernel a c) (fun x => exp (a*c)*exp (-a*x)) (Ioi c) := by
    intro x h
    dsimp only
    rw [rayKernel,abs_of_nonneg (sub_nonneg.mpr (le_of_lt h)),← exp_add]
    congr 1
    ring
  have hn : -a < 0 := neg_neg_of_pos ha
  have hi : Integrable (rayKernel a c) := by
    rw [← integrableOn_univ,← union_compl_self (Iic c),compl_Iic,integrableOn_union]
    exact ⟨(integrableOn_congr_fun hl measurableSet_Iic).mpr
      ((integrableOn_exp_mul_Iic ha c).const_mul _),
      (integrableOn_congr_fun hu measurableSet_Ioi).mpr
      ((integrableOn_exp_mul_Ioi hn c).const_mul _)⟩
  refine ⟨hi,?_⟩
  rw [← integral_add_compl (measurableSet_Iic (a := c)) hi,compl_Iic,
    setIntegral_congr_fun measurableSet_Iic hl,setIntegral_congr_fun measurableSet_Ioi hu,
    integral_const_mul,integral_const_mul,integral_exp_mul_Iic ha,integral_exp_mul_Ioi hn,
    neg_mul,exp_neg]
  have h := exp_pos (a*c)
  field_simp
  ring

theorem rayKernel_bound {a : ℝ} (ha : 0 < a) (c : ℝ) {A : ℝ} (hA : 0 ≤ A)
    {f : ℝ → ℝ} (mf : Measurable f)
    (h : ∀ x, |f x| ≤ A*exp (-a*|(|x|-c)|)) :
    Integrable f ∧ (∫ x, |f x|) ≤ 4*A/a := by
  have ht (x : ℝ) : exp (-a*|(|x|-c)|) ≤ rayKernel a c x + rayKernel a (-c) x := by
    unfold rayKernel
    rcases le_total 0 x with hx|hx
    · rw [abs_of_nonneg hx]
      exact le_add_of_nonneg_right (exp_pos _).le
    · rw [abs_of_nonpos hx,show -x-c = -(x- -c) by ring,abs_neg]
      exact le_add_of_nonneg_left (exp_pos _).le
  obtain ⟨hi,he⟩ := rayKernel_mass ha c
  obtain ⟨hj,hj'⟩ := rayKernel_mass ha (-c)
  have hk := (hi.add hj).const_mul A
  have hb (x : ℝ) : |f x| ≤ A*(rayKernel a c x + rayKernel a (-c) x) :=
    (h x).trans (mul_le_mul_of_nonneg_left (ht x) hA)
  have hf : Integrable f := hk.mono' mf.aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs]
    exact hb x)
  have hh := integral_mono hf.abs hk hb
  simp only [Pi.add_apply,integral_const_mul,integral_add hi hj,he,hj'] at hh
  refine ⟨hf,hh.trans_eq ?_⟩
  ring

end
end V8.RealModel
