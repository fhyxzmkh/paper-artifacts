import V8Math.PathProjection
import V8Math.RawPairDensity
import V8Math.SampleMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I]

theorem rowWeight_meas (w : I → ℝ) : Measurable (rowWeight w) := by
  unfold rowWeight rowRead;fun_prop

theorem rowWeight_one (w : I → ℝ) : (∫ x, rowWeight w x ∂gaussianRows I) = 1 := by
  have ht (t : ℝ) : (∫ u, shiftLikelihood t u ∂standardG) = 1 := (standardG_tilt t).2
  simp_rw [rowWeight_product]
  rw [gaussianRows,integral_fintype_prod_eq_prod (fun i => shiftLikelihood (w i))]
  simp [ht]

theorem rowTranslate_law (w : I → ℝ) :
    ProjectedDensity (fun x => x+w) (gaussianRows I) (gaussianRows I) (rowWeight w) := by
  have hp (i : I) : MeasurePreserving (fun y => y+w i) standardG (gaussianReal (w i) 1) := by
    refine ⟨measurable_id'.add_const _,?_⟩
    rw [standardG,gaussianReal_map_add_const,zero_add]
  have hm : MeasurePreserving (fun x => x+w) (gaussianRows I)
      (Measure.pi fun i => gaussianReal (w i) 1) :=
    measurePreserving_pi (fun _ => standardG) (fun i => gaussianReal (w i) 1)
      (f := fun i y => y+w i) hp
  have hn (x : I → ℝ) : 0 ≤ rowWeight w x := (Real.exp_pos _).le
  refine ⟨rowWeight_meas w,hn,?_⟩
  rw [hm.map_eq]
  apply Measure.pi_eq
  intro s hs
  have hi := ((rowWeight_lp w).integrable (by norm_num)).restrict (s := Set.pi Set.univ s)
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hn)]
  have e (i : I) : gaussianReal (w i) 1 (s i) =
      ENNReal.ofReal (∫ y in s i, shiftLikelihood (w i) y ∂standardG) := by
    have h₀ := (shiftLikelihood_lp (w i)).integrable (by norm_num)
    rw [gaussian_shift_density,withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal h₀.restrict (ae_of_all _ fun _ => (Real.exp_pos _).le)]
  simp_rw [e,rowWeight_product]
  rw [gaussianRows,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_prod (fun i => shiftLikelihood (w i))]
  apply ENNReal.ofReal_prod_of_nonneg
  exact fun _ _ => integral_nonneg fun _ => (Real.exp_pos _).le

theorem rowRead_zero_mean (w : I → ℝ) :
    (∫ x, rowRead w x ∂gaussianRows I) = 0 := by
  rw [gaussianRows,rowRead_expectation standardG_memLp,integral_id_gaussianReal]
  simp

theorem vectorEnergy_int (I : Type) [Fintype I] : Integrable vectorEnergy (gaussianRows I) := by
  simp_rw [show vectorEnergy (I := I) = fun x => ∑ i, x i^2 from funext vectorEnergy_eq]
  exact integrable_finsetSum _ fun i _ =>
    (standardG_memLp.comp_measurePreserving (gaussianCoord i)).integrable_sq

end
end V8.RealModel
