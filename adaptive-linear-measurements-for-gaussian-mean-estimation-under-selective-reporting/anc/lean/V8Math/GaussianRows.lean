import V8Math.ProjectionClaim

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

omit [Fintype κ] in
theorem observeRows_meas (b : κ → ι → ℝ) : Measurable (observeRows b) := by
  apply Measurable.of_eval
  intro j
  apply Finset.measurable_sum
  intro i _
  exact (measurable_pi_apply i).const_mul _

theorem charFun_pi_real (Q : Measure (ι → ℝ)) (t : EuclideanSpace ℝ ι) :
    charFun (Q.map (WithLp.toLp 2)) t =
      ∫ y, Complex.exp ((rowRead t.ofLp y:ℂ) * Complex.I) ∂Q := by
  have h : Measurable (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    (PiLp.continuous_toLp 2 _).measurable
  rw [charFun_apply,integral_map h.aemeasurable (by fun_prop)]
  simp only [PiLp.inner_apply,RCLike.inner_apply,conj_trivial,rowRead]

theorem gaussianRows_char (w : ι → ℝ) :
    (∫ y, Complex.exp ((rowRead w y:ℂ) * Complex.I) ∂gaussianRows ι) =
      Complex.exp (-((∑ i, w i ^ 2 : ℝ):ℂ)/2) := by
  rw [← charFun_pi_real (gaussianRows ι) (WithLp.toLp 2 w),gaussianRows,charFun_pi]
  simp_rw [standardG,charFun_gaussianReal,← Complex.exp_sum]
  simp [Finset.sum_div,neg_div]

theorem gaussianRows_preserving {b : κ → ι → ℝ} (ho : OrthoRows b) :
    MeasurePreserving (observeRows b) (gaussianRows ι) (gaussianRows κ) := by
  have hm := observeRows_meas b
  refine ⟨hm,?_⟩
  have he : MeasurableEmbedding (WithLp.toLp 2 : (κ → ℝ) → EuclideanSpace ℝ κ) :=
    (MeasurableEquiv.toLp 2 (κ → ℝ)).measurableEmbedding
  apply he.map_injective
  apply Measure.ext_of_charFun
  funext t
  have hf : Measurable (rowRead t.ofLp) := by
    apply Finset.measurable_sum
    intro j _
    exact (measurable_pi_apply j).const_mul _
  rw [charFun_pi_real,charFun_pi_real,integral_map hm.aemeasurable (by fun_prop),
    gaussianRows_char]
  have e (x : ι → ℝ) : rowRead t.ofLp (observeRows b x) = rowRead (rowMix b t.ofLp) x :=
    (rowRead_mix b t.ofLp x).symm
  simp_rw [e]
  rw [gaussianRows_char,ortho_mix_energy ho]

theorem signInput_zero (ι : Type) [Fintype ι] :
    signInput ι 0 = (gaussianRows ι).prod standardG := by
  have e : signSignal 0 = standardG := by
    simp [signSignal,signBase,signWeight]
  rw [signInput,signSample,gaussianRows,e]

theorem appendReal_preserving (ι : Type) [Fintype ι] :
    MeasurePreserving (fun r : (ι → ℝ) × ℝ => appendReal r.1 r.2) (signInput ι 0)
      (gaussianRows (Option ι)) := by
  rw [signInput_zero]
  have he : (fun r : (ι → ℝ) × ℝ => appendReal r.1 r.2) = (splitRow ι).symm := by
    funext r
    apply (splitRow ι).injective
    rw [MeasurableEquiv.apply_symm_apply]
    exact Prod.ext (funext fun _ => rfl) rfl
  rw [he]
  exact joinRow_preserving ι

theorem projection_reference {B : κ → Option ι → ℝ} (ho : OrthoRows B) :
    MeasurePreserving (projectRows B) (signInput ι 0) (gaussianRows κ) :=
  (gaussianRows_preserving ho).comp (appendReal_preserving ι)

end
end V8.RealModel
