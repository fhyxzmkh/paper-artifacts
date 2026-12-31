import V8Math.SignedReference
import V8Math.ShapeDelta

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem signed_likelihood_deviation {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) (z : Fin 4 → ℝ) :
    |tensorTerm 4 (shapeWeight ε h) z-1| ≤ (1+ε)^4-1 := by
  have hl : (1-ε)^4 ≤ tensorTerm 4 (shapeWeight ε h) z := by
    unfold tensorTerm
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (f := fun _ : Fin 4 => 1-ε)
        (g := fun i => shapeWeight ε h (z i)) (fun _ _ => sub_nonneg.mpr he.2)
        (fun i _ => (hh.range he.1 (z i)).1))
  have hu : tensorTerm 4 (shapeWeight ε h) z ≤ (1+ε)^4 := by
    unfold tensorTerm
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin] using
      (Finset.prod_le_prod₀ (s := Finset.univ) (g := fun _ : Fin 4 => 1+ε)
        (fun i _ => hh.nonneg he _) (fun i _ => (hh.range he.1 (z i)).2))
  refine abs_le.mpr ⟨?_,sub_le_sub_right hu _⟩
  have hb : 2 ≤ (1+ε)^4+(1-ε)^4 := by nlinarith only [sq_nonneg ε,pow_nonneg he.1 4]
  linarith only [hl,hb]

theorem signed_expect_deviation {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) {f : (Fin 4 → ℝ) → ℝ} (hf : Integrable f (gaussianRows (Fin 4))) :
    |(∫ z, f z ∂SignedGroupLaw ε h)-(∫ z, f z ∂gaussianRows (Fin 4))| ≤
      ((1+ε)^4-1)*(∫ z, |f z| ∂gaussianRows (Fin 4)) := by
  let P := gaussianRows (Fin 4)
  let L := tensorTerm 4 (shapeWeight ε h)
  let J := (1+ε)^4-1
  have hJ : 0 ≤ J := sub_nonneg.mpr (one_le_pow₀ (by linarith [he.1]))
  have hB : UniformBound (fun z => L z-1) := ⟨J,hJ,signed_likelihood_deviation hh he⟩
  have hM : Measurable (fun z => L z-1) := by
    have hL : Measurable L := Finset.measurable_prod _ (fun i _ =>
      (hh.weightMeas ε).comp (measurable_pi_apply i))
    exact hL.sub_const _
  have hI := hB.mul_integrable hM hf
  have hIL : Integrable (fun z => f z*L z) P := by
    have hh' := hI.add hf
    refine hh'.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    ring
  rw [signed_group_integral hh he]
  change |(∫ z, f z*L z ∂P)-(∫ z, f z ∂P)| ≤ J*(∫ z, |f z| ∂P)
  rw [← integral_sub hIL hf]
  simp_rw [show ∀ z, f z*L z-f z = f z*(L z-1) from fun z => by ring]
  have hm (z : Fin 4 → ℝ) : |f z*(L z-1)| ≤ J*|f z| := by
    rw [abs_mul,mul_comm J]
    exact mul_le_mul_of_nonneg_left (signed_likelihood_deviation hh he z) (abs_nonneg _)
  have hn := norm_integral_le_integral_norm (μ := P) (fun z => f z*(L z-1))
  simp only [Real.norm_eq_abs] at hn
  rw [← integral_const_mul]
  exact hn.trans (integral_mono hI.abs (hf.abs.const_mul _) hm)

end
end V8.RealModel
