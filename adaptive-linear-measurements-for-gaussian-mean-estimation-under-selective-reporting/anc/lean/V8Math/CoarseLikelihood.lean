import V8Math.CoarseNumbers
import V8Math.ShiftPairLaw

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {ε t : ℝ} {G W : Ω → ℝ}

theorem six_likelihood (he : ε ∈ Icc (0:ℝ) 0.01)
    (mg : Measurable G) (mw : Measurable W)
    (hg : ∀ x, 0 ≤ G x) (hw : ∀ x, W x ∈ Icc ((1-ε)^6) ((1+ε)^6))
    (hl : MemLp G 2 P) (hi : (∫ x, G x ∂P) = 1)
    (hs : (∫ x, G x^2 ∂P) = Real.exp (6*t^2)) :
    RmsBound P (fun x => G x*W x-1) (((1+ε)^6-1)*Real.exp (3*t^2)+√(Real.exp (6*t^2)-1)) ∧
    RmsBound P (fun x => G x*W x) ((1+ε)^6*Real.exp (3*t^2)) := by
  have h₀ : 1 ≤ (1+ε)^6 := one_le_pow₀ (by linarith [he.1])
  have hG : RmsBound P G (Real.exp (3*t^2)) := by
    refine ⟨hl,Real.sqrt_le_iff.mpr ⟨(Real.exp_pos _).le,?_⟩⟩
    rw [hs,sq (Real.exp _),← Real.exp_add,show 3*t^2+3*t^2=6*t^2 by ring]
  have hL := (hG.scale ((1+ε)^6) (by positivity)).shrink (f := fun x => G x*W x) (mg.mul mw) (by
    apply ae_of_all
    intro x
    have hn : 0 ≤ W x := le_trans (by positivity) (hw x).1
    rw [abs_of_nonneg (mul_nonneg (hg x) hn),mul_comm (G x)]
    exact mul_le_mul_of_nonneg_right (hw x).2 (hg x))
  have h₁ : RmsBound P (fun x => G x-1) (√(Real.exp (6*t^2)-1)) := by
    refine ⟨hl.sub (memLp_const 1),?_⟩
    rw [rms,mean_sq_center hl,hs,hi,show ∀ a : ℝ, a+1^2-2*1*1=a-1 by intro;ring]
  have h₂ := (hG.scale ((1+ε)^6-1) (sub_nonneg.mpr h₀)).shrink (f := fun x => G x*W x-G x)
      ((mg.mul mw).sub mg) (by
    apply ae_of_all
    intro x
    have h : |W x-1| ≤ (1+ε)^6-1 := abs_le.mpr
      ⟨by linarith only [(sixth_band he).2,(hw x).1],by linarith only [(hw x).2]⟩
    rw [← mul_sub_one,abs_mul,abs_of_nonneg (hg x),mul_comm (G x)]
    exact mul_le_mul_of_nonneg_right h (hg x))
  have h₃ := h₂.add h₁
  simp only [sub_add_sub_cancel] at h₃
  exact ⟨h₃,hL⟩

end
end V8.RealModel
