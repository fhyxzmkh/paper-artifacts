import V8Math.TiltTranslate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gaussian_square_plus {f : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (hm : (∫ x, f x ∂standardG) = 0) (a : ℝ) :
    (∫ x, (f x+a)^2 ∂standardG) = (∫ x, f x^2 ∂standardG) + a^2 := by
  have h := gaussian_square_mix hf (memLp_const (1:ℝ)) 1 a
  simp only [one_mul,mul_one,one_pow,hm,mul_zero,add_zero,integral_const,probReal_univ,one_smul] at h
  exact h

theorem quadHermite_mean : (∫ x, quadHermite x ∂standardG) = 0 := by
  rw [normalCoeff_zero quadHermite_lp |>.symm,normalCoeff_quad]
  norm_num

theorem quadHermite_first : (∫ x, quadHermite x*x ∂standardG) = 0 := by
  apply integral_odd_standardG (by unfold quadHermite;fun_prop)
  intro x
  rw [quadHermite,quadHermite,neg_sq,mul_neg]

theorem translatedId_lp (a : ℝ) : MemLp (fun x : ℝ => x+a) 2 standardG :=
  standardG_memLp.add (memLp_const a)

theorem translatedId_norm (a : ℝ) : gNorm (fun x : ℝ => x+a) = √(1+a^2) := by
  rw [gNorm,gaussian_square_plus standardG_memLp integral_id_gaussianReal a,standardG_second]

theorem quadHermite_translate (a x : ℝ) :
    quadHermite (x+a) = quadHermite x + 2*a*x + a^2 := by
  unfold quadHermite
  ring

theorem translatedQuad_lp (a : ℝ) : MemLp (fun x => quadHermite (x+a)) 2 standardG := by
  simp_rw [quadHermite_translate]
  exact (quadHermite_lp.add (standardG_memLp.const_mul _)).add (memLp_const _)

theorem translatedQuad_norm (a : ℝ) :
    gNorm (fun x => quadHermite (x+a)) = √(2+4*a^2+a^4) := by
  let f := fun x => quadHermite x + 2*a*x
  have hf : MemLp f 2 standardG := quadHermite_lp.add (standardG_memLp.const_mul _)
  have hm : (∫ x, f x ∂standardG) = 0 := by
    unfold f
    rw [integral_add (quadHermite_lp.integrable (by norm_num))
        ((standardG_memLp.integrable (by norm_num)).const_mul _),integral_const_mul,
        quadHermite_mean,integral_id_gaussianReal]
    ring
  have hi := gaussian_square_mix quadHermite_lp standardG_memLp 1 (2*a)
  simp only [one_mul,one_pow,quadHermite_first,mul_zero,add_zero,quadHermite_second,
    standardG_second,mul_one] at hi
  simp_rw [quadHermite_translate]
  rw [gNorm,gaussian_square_plus hf hm,show (∫ x, f x^2 ∂standardG) = 2+(2*a)^2 from hi]
  congr 1
  ring

theorem gNorm_pointwise {f g : ℝ → ℝ} (mf : Measurable f) (hg : MemLp g 2 standardG)
    (hle : ∀ x, |f x| ≤ |g x|) : MemLp f 2 standardG ∧ gNorm f ≤ gNorm g := by
  have hf := hg.mono mf.aestronglyMeasurable (ae_of_all _ hle)
  refine ⟨hf,Real.sqrt_le_sqrt (integral_mono hf.integrable_sq hg.integrable_sq ?_)⟩
  exact fun x => sq_le_sq.mpr (hle x)

end
end V8.RealModel
