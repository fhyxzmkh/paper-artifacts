import V8Math.CopiesFourth
import V8Math.RmsBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
  {f : Ω → ℝ} {u v : ℝ}

structure FourthBound {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) (f : Ω → ℝ)
    (u : ℝ) : Prop where
  second : RmsBound P f u
  square : RmsBound P (fun x => f x^2) (u^2)

theorem FourthBound.of_four [IsProbabilityMeasure P] (hf : FourthLp f P) (hu : 0 ≤ u)
    (hh : (∫ x, f x^4 ∂P) ≤ u^4) : FourthBound P f u := by
  have he : (∫ x, (f x^2)^2 ∂P) ≤ (u^2)^2 := by
    simp only [← pow_mul,show (2:ℕ)*2=4 from rfl];exact hh
  have hs : rms P (fun x => f x^2) ≤ u^2 := Real.sqrt_le_iff.mpr ⟨sq_nonneg _,he⟩
  have ht := integral_cauchy hf.square (memLp_const (1:ℝ))
  simp only [one_pow,mul_one,integral_const,probReal_univ,one_smul,Real.sqrt_one] at ht
  exact ⟨⟨hf.second,Real.sqrt_le_iff.mpr ⟨hu,(le_abs_self _).trans (ht.trans hs)⟩⟩,
    ⟨hf.square,hs⟩⟩

theorem FourthBound.relax (hf : FourthBound P f u) (h : u ≤ v) : FourthBound P f v :=
  ⟨hf.second.relax h,hf.square.relax
    (pow_le_pow_left₀ ((rms_nonneg _ _).trans hf.second.bound) h 2)⟩

theorem FourthBound.four (hf : FourthBound P f u) :
    (∫ x, f x^4 ∂P) ≤ u^4 := by
  have h := pow_le_pow_left₀ (rms_nonneg _ _) hf.square.bound 2
  rw [rms_sq] at h
  simpa only [← pow_mul,show (2:ℕ)*2=4 from rfl] using h

theorem FourthBound.lp (hf : FourthBound P f u) : FourthLp f P :=
  ⟨hf.second.lp,hf.square.lp⟩

theorem FourthBound.add_const [IsProbabilityMeasure P] (hf : FourthBound P f u) (a : ℝ) :
    FourthBound P (fun x => f x+a) (u+|a|) := by
  have hu := (rms_nonneg _ _).trans hf.second.bound
  refine FourthBound.of_four (hf.lp.add (FourthLp.const a)) (by positivity) ?_
  have hi : MemLp (fun x => f x^2+2*a*f x) 2 P :=
    hf.square.lp.add (hf.second.lp.const_mul _)
  have h := (rms_add hi (memLp_const (a^2))).trans (add_le_add
    (rms_add hf.square.lp (hf.second.lp.const_mul _)) (rms_const P _))
  have he (x) : f x^2+2*a*f x+a^2 = (f x+a)^2 := by ring
  simp only [he,rms_scale,probReal_univ,Real.sqrt_one,mul_one,abs_of_nonneg (sq_nonneg a),
    abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)] at h
  have ht : rms P (fun x => (f x+a)^2) ≤ (u+|a|)^2 := by
    linarith only [h,hf.square.bound,mul_le_mul_of_nonneg_left hf.second.bound (abs_nonneg a),
      sq_abs a]
  have hs := pow_le_pow_left₀ (rms_nonneg _ _) ht 2
  rw [rms_sq] at hs
  simpa only [← pow_mul,show (2:ℕ)*2=4 from rfl] using hs

end
end V8.RealModel
