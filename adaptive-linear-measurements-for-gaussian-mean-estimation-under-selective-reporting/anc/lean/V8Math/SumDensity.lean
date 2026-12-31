import V8Math.GaussianChi

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open ContinuousLinearMap

theorem iid_density {A : Measure ℝ} [IsProbabilityMeasure A] (b : ℕ)
    {w : ℝ → ℝ} (hi : MemLp w 2 standardG) (hw : ∀ x, 0 ≤ w x)
    (he : A = standardG.withDensity (fun x => ENNReal.ofReal (w x))) :
    Measure.pi (fun _ : Fin b => A) =
      (gaussianRows (Fin b)).withDensity (fun y => ENNReal.ofReal (tensorTerm b w y)) := by
  apply Measure.pi_eq
  intro s hs
  have ht := ((tensorTerm_lp b hi).integrable (by norm_num)).restrict
    (s := Set.pi Set.univ s)
  have h0 (y) : 0 ≤ tensorTerm b w y := Finset.prod_nonneg fun _ _ => hw _
  rw [withDensity_apply _ (MeasurableSet.univ_pi hs),
    ← ofReal_integral_eq_lintegral_ofReal ht (ae_of_all _ h0)]
  have e (i : Fin b) : A (s i) = ENNReal.ofReal (∫ y in s i, w y ∂standardG) := by
    rw [he,withDensity_apply _ (hs i),
      ← ofReal_integral_eq_lintegral_ofReal (hi.integrable (by norm_num)).restrict (ae_of_all _ hw)]
  simp_rw [e]
  rw [gaussianRows,Measure.restrict_pi_pi]
  unfold tensorTerm
  rw [integral_fintype_prod_eq_prod (fun _ : Fin b => w),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => integral_nonneg hw)]

theorem conditionalView_adjoint {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {Q : Measure α} [IsProbabilityMeasure Q] {P : Measure Ω} [IsProbabilityMeasure P] {T : α → Ω}
    {f : α → ℝ} {L : Ω → ℝ} (ht : MeasurePreserving T Q P)
    (hf : MemLp f 2 Q) (hl : MemLp L 2 P) (h : ConditionalView T Q f L) :
    hl.toLp L = adjoint (pullL2 ht) (hf.toLp f) := by
  let g := adjoint (pullL2 ht) (hf.toLp f)
  have he : L =ᵐ[P] g := by
    apply Integrable.ae_eq_of_forall_setIntegral_eq _ _ (hl.integrable (by norm_num))
      ((Lp.memLp g).integrable (by norm_num))
    intro s hs _
    rw [conditionalView_integral ht h (hf.integrable (by norm_num)) hs]
    unfold g
    rw [adjoint_setIntegral ht _ hs]
    exact integral_congr_ae (ae_restrict_of_ae hf.coeFn_toLp.symm)
  exact Lp.ext (hl.coeFn_toLp.trans he)

theorem tiltVector_zero :
    (fun y => tiltVector 0 y) =ᵐ[standardG] (fun _ => 1) := by
  filter_upwards [(shiftLikelihood_lp 0).coeFn_toLp] with y hy
  simp only [tiltVector,hy,shiftLikelihood]
  norm_num

theorem gaussianChiSquare_from_lp {A : Measure ℝ} {L : ℝ → ℝ}
    (ml : Measurable L) (hl : ∀ z, 0 ≤ L z) (hi : MemLp L 2 standardG)
    (he : A = standardG.withDensity (fun z => ENNReal.ofReal (L z))) :
    GaussianChiSquare A (‖hi.toLp L - tiltVector 0‖^2) := by
  have hu : MemLp (fun y => L y-1) 2 standardG := hi.sub (memLp_const 1)
  refine ⟨L,ml,hl,he,hu.integrable_sq,?_⟩
  have hv : hu.toLp _ = hi.toLp L - tiltVector 0 := by
    apply Lp.ext
    filter_upwards [hu.coeFn_toLp,hi.coeFn_toLp,tiltVector_zero,
      Lp.coeFn_sub (hi.toLp L) (tiltVector 0)] with z hz hw ht hs
    simp only [hz,hs,Pi.sub_apply,hw,ht]
  rw [realLp_square hu,hv]

theorem standardized_chi {A : Measure ℝ} [IsProbabilityMeasure A] {b : ℕ} (hb : 0 < b)
    {w : ℝ → ℝ} (hi : MemLp w 2 standardG) (hw : ∀ x, 0 ≤ w x)
    (he : A = standardG.withDensity (fun x => ENNReal.ofReal (w x))) :
    GaussianChiSquare (standardizedLaw A b) (‖sumTensor hb hi - tiltVector 0‖^2) := by
  have ht := standardSum_preserving hb
  have hf := tensorTerm_lp b hi
  have h0 (y) : 0 ≤ tensorTerm b w y := Finset.prod_nonneg fun _ _ => hw _
  obtain ⟨L,hL,hpos⟩ := conditionalView_nonnegative (standardSum b) h0 (gaussianRows (Fin b))
  have hl := conditionalView_lp ht hL (by norm_num) hf
  have hp := conditionalView_density ht hL hf h0 hpos
  rw [← iid_density b hi hw he] at hp
  have hh := gaussianChiSquare_from_lp hL.1 hpos hl hp.2.2
  rw [conditionalView_adjoint ht hf hl hL] at hh
  exact hh

end
end V8.RealModel
