import V8Math.ProjectedBinaryTangent
import V8Math.ProjectedShift
import V8Math.ProjectedTailBridgeGain
import V8Math.ProjectedIndividualOptimal
import V8Math.ProjectedRows


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 280000

namespace V8.RealModel
noncomputable section

/-- The expected binary gain for any decoder of the measured rows is bounded by the
kernel at its score representative plus the centering shift. -/
theorem ScorePath.Regular.projected_design_expected_tangent {I J : Type} [Fintype I]
    {q : ScorePath} (hq : q.Regular) {a : ℝ} (ha : a ∈ pathInterval)
    {B : J → I → ℝ} {C : I → I → ℝ}
    {ψ y : ℝ → ℝ} (hy : Continuous y) (hψ : ∀ t, HasDerivAt ψ (y t) t)
    (hψa : ψ a ≤ 0) {w : (J → ℝ) → ℝ} (mw : Measurable w)
    (hw : ∀ z, w z ∈ Icc (-1:ℝ) 1) :
    (∫ x, projectedBinaryGainIntegrand a (ψ a) (y a) (w (observeRows B x))
      (q.representative C a x) ∂repetitions I (q.law a)) ≤
      ∫ x, projectedKernel a (ψ a) (q.representative C a x+y a) ∂repetitions I (q.law a) := by
  let μ := repetitions I (q.law a)
  let u (x : I → ℝ) := w (observeRows B x)
  let S := q.representative C a
  let _ := hq.prob a ha
  have mu : Measurable u := mw.comp (observeRows_meas B)
  have hu : ∀ x, u x ∈ Icc (-1:ℝ) 1 := fun x => hw (observeRows B x)
  obtain ⟨hb,hG⟩ := projected_gain_closed_bounded_path ha hy hψ mu hu
  have ha' : |a| ≤ 1 := abs_le.mpr ha
  have hclip : projectedGainParameterClip a = a :=
    projected_gain_parameter_clip_eq ⟨by linarith only [ha.1],by linarith only [ha.2]⟩
  have hf : MemLp (fun x => projectedGain a (ψ a) (u x)) 2 μ := by
    simpa only [hclip] using hb.test_bound.two (hb.meas a) (P := μ)
  have hi : Integrable (fun x => projectedActionGainDerivative a (ψ a) (y a) (u x)) μ :=
    hG.integrable hb.slope
  have hS : MemLp S 2 μ := hq.lp ha C
  have hG : Integrable (fun x => projectedBinaryGainIntegrand a (ψ a) (y a) (u x) (S x)) μ :=
    hi.add (hf.integrable_mul hS)
  have hK : Integrable (fun x => projectedKernel a (ψ a) (S x+y a)) μ :=
    projected_kernel_integrable ha' hψa (hS.add (memLp_const (y a)))
  exact integral_mono hG hK fun x => projected_binary_gain_tangent_le ha' hψa (hu x)

end
end V8.RealModel



open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.TailBridge
noncomputable section

def projectedDesignGain {I J : Type} [Fintype I] [Fintype J] (b : TailBridge)
    (B : J → I → ℝ) (w : (J → ℝ) → ℝ) (a : ℝ) :=
  ∫ x, projectedBinaryGainIntegrand a (b.projectedRiskPotential (Fintype.card J) a)
    (b.projectedRiskShift (Fintype.card J) a) (w (observeRows B x))
    (b.path.representative (gramEntry B) a x) ∂repetitions I (b.law a)

def projectedIndividualGain {I : Type} [Fintype I] (b : TailBridge) (a : ℝ) :=
  ∫ x : I → ℝ, projectedBinaryGainIntegrand a (b.projectedRiskPotential (Fintype.card I) a)
    (b.projectedRiskShift (Fintype.card I) a) (b.projectedIndividualAction x)
    (∑ j, b.score a (x j)) ∂repetitions I (b.law a)

private theorem projected_ortho_unit {I : Type} [Fintype I] :
    OrthoRows (unitRow : I → I → ℝ) := by
  classical
  intro i j
  change rowRead (unitRow i) (unitRow j) = _
  rw [rowRead_unit]
  simp [unitRow,eq_comm]

private theorem projected_observe_unit {I : Type} [Fintype I] (x : I → ℝ) :
    observeRows (unitRow : I → I → ℝ) x = x := by
  funext i
  exact rowRead_unit i x

private theorem projected_rep_unit {I : Type} [Fintype I] (b : TailBridge) (a : ℝ) (x : I → ℝ) :
    b.path.representative (gramEntry unitRow) a x = ∑ j, b.score a (x j) := by
  classical
  have hc (i : I) : readColumn unitRow i = unitRow i := by
    funext j
    simp [readColumn,unitRow,eq_comm]
  have hg (i j : I) : gramEntry unitRow i j = if i=j then 1 else 0 := by
    rw [gramEntry,hc i,hc j,rowRead_unit]
    simp [unitRow,eq_comm]
  change proxyDiagonal (gramEntry unitRow) (b.score a) x -
    proxyOff (gramEntry unitRow) (b.space a) (b.speed a) x = _
  have hOff : proxyOff (gramEntry unitRow) (b.space a) (b.speed a) x = 0 := by
    unfold proxyOff
    refine Finset.sum_eq_zero fun j _ => Finset.sum_eq_zero fun i hi => ?_
    rw [hg,ite_eq_right (Finset.mem_erase.mp hi).1,zero_mul]
  simp only [proxyDiagonal,hg,ite_true,one_mul,hOff,sub_zero]

theorem Safe.projected_design_gain_integral {I J : Type} [Fintype I] [Fintype J]
    {b : TailBridge} {l : ℝ} (hs : b.Safe l) (ht : b.h ≤ b.t)
    {B : J → I → ℝ} (ho : OrthoRows B) {w : (J → ℝ) → ℝ} (mw : Measurable w)
    (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) :
    IntervalIntegrable (b.projectedDesignGain B w) volume (-1) 1 ∧
      1-b.projectedNormalizedRisk B w = (∫ a in (-1:ℝ)..1, b.projectedDesignGain B w a)/2 :=
  (hs.regular ht).projected_binary_gain_with_integrability (gram_represents ho)
    (hs.projected_risk_shift_continuous _) (hs.projected_risk_potential_deriv _)
    (hs.projected_risk_potential_neg_one _) (b.projected_risk_potential_one _) mw hw

theorem Safe.projected_individual_gain_integral {I : Type} [Fintype I]
    {b : TailBridge} {l : ℝ} (hs : b.Safe l) (ht : b.h ≤ b.t) :
    IntervalIntegrable (b.projectedIndividualGain (I := I)) volume (-1) 1 ∧
      1 - b.projectedIndividualRisk (b.projectedIndividualAction : (I → ℝ) → ℝ) =
        (∫ a in (-1:ℝ)..1, b.projectedIndividualGain (I := I) a)/2 := by
  let u : (I → ℝ) → ℝ := b.projectedIndividualAction
  have hGain : b.projectedDesignGain (unitRow : I → I → ℝ) u = b.projectedIndividualGain (I := I) := by
    funext a
    unfold projectedDesignGain projectedIndividualGain
    apply integral_congr_ae
    exact ae_of_all _ fun x => by simp only [projected_observe_unit,projected_rep_unit,u]
  have hRisk : b.projectedNormalizedRisk (unitRow : I → I → ℝ) u = b.projectedIndividualRisk u := by
    simp only [projectedNormalizedRisk,projectedIndividualRisk,projected_observe_unit]
  have h := hs.projected_design_gain_integral ht (B := (unitRow : I → I → ℝ)) (w := u)
    projected_ortho_unit hs.projected_individual_action_measurable projected_individual_action_range
  rw [hGain,hRisk] at h
  exact h

/-- A uniform expected gain comparison integrates to the same additive risk comparison. -/
theorem Safe.projected_integrate_risk_comparison {I J : Type} [Fintype I] [Fintype J]
    {b : TailBridge} {l : ℝ} (hs : b.Safe l) (ht : b.h ≤ b.t)
    {B : J → I → ℝ} (ho : OrthoRows B) {w : (J → ℝ) → ℝ} (mw : Measurable w)
    (hw : ∀ x, w x ∈ Icc (-1:ℝ) 1) {E : ℝ}
    (hE : ∀ a ∈ pathInterval,
      b.projectedDesignGain B w a ≤ (b.projectedIndividualGain (I := J) a)+E) :
    b.projectedIndividualRisk (b.projectedIndividualAction : (J → ℝ) → ℝ) - E ≤
      b.projectedNormalizedRisk B w := by
  obtain ⟨hB,hG⟩ := hs.projected_design_gain_integral ht ho mw hw
  obtain ⟨hI,hG'⟩ := hs.projected_individual_gain_integral (I := J) ht
  have hC : IntervalIntegrable (fun _ : ℝ => E) volume (-1) 1 := intervalIntegrable_const
  have hIC : IntervalIntegrable (fun a => b.projectedIndividualGain (I := J) a+E) volume (-1) 1 :=
    hI.add hC
  have h := intervalIntegral.integral_mono_on (by norm_num : (-1:ℝ) ≤ 1) hB hIC hE
  rw [intervalIntegral.integral_add hI hC,intervalIntegral.integral_const,smul_eq_mul] at h
  linarith only [h,hG,hG']

private theorem projected_normalization_loss_le {h : ℝ} (hh : 0 < h) (u : ℝ)
    {a : ℝ} (ha : a ∈ Icc (-1:ℝ) 1) :
    (h*clipLocation (u/h)-h*a)^2 ≤ (u-h*a)^2 := by
  have he : h*(u/h) = u := by field_simp [hh.ne']
  calc
    _ = h^2*(clipLocation (u/h)-a)^2 := by rw [← mul_sub,mul_pow]
    _ ≤ h^2*(u/h-a)^2 := mul_le_mul_of_nonneg_left (clipLocation_sq ha (u/h)) (sq_nonneg h)
    _ = _ := by rw [← mul_pow,mul_sub,he]

theorem Safe.projected_fixed_risk_from_gain {N m : ℕ} (hm : m ≤ N) {b : TailBridge} {l : ℝ}
    (hs : b.Safe l) (ht : b.h ≤ b.t) (hh : b.h ∈ Icc (-1:ℝ) 1)
    (hp : InBand b.h (1/2) (b.law 1)) (hn : InBand (-b.h) (1/2) (b.law (-1))) {E : ℝ}
    (hE : ∀ (B : Fin m → Fin N → ℝ), OrthoRows B → ∀ w : (Fin m → ℝ) → ℝ,
      Measurable w → (∀ x, w x ∈ Icc (-1:ℝ) 1) → ∀ a ∈ pathInterval,
      b.projectedDesignGain B w a ≤ b.projectedIndividualGain (I := Fin m) a+E) :
    b.h^2*(b.projectedIndividualRisk (b.projectedIndividualAction : (Fin m → ℝ) → ℝ)-E) ≤
      fixedMinimax N m (1/2) := by
  apply fixed_pair_lower_of_padded hm hh hp hn
  intro B hB δ mδ hδ
  let w (z : Fin m → ℝ) := clipLocation (δ z/b.h)
  have hw : ∀ x, w x ∈ Icc (-1:ℝ) 1 := fun _ => clipLocation_mem _
  have mw : Measurable w := by
    have hclip : Continuous clipLocation := by unfold clipLocation; fun_prop
    exact hclip.measurable.comp (mδ.div_const _)
  have hG := hs.projected_integrate_risk_comparison ht hB mw hw (hE B hB w mw hw)
  have hscale := b.projected_scaled_binary_risk B w
  have δBound : UniformBound δ := ⟨1,zero_le_one,fun x => abs_le.mpr (hδ x)⟩
  have wBound : UniformBound (fun z => b.h*w z) :=
    (UniformBound.const b.h).mul ⟨1,zero_le_one,fun x => abs_le.mpr (hw x)⟩
  have hmin {a : ℝ} (ha : |a| ≤ 1) :
      squareRisk (b.law a) (b.h*a) (fixedOutput B (fun z => b.h*w z)) ≤
        squareRisk (b.law a) (b.h*a) (fixedOutput B δ) := by
    let _ := hs.prob ha
    have m₁ := fixedOutput_meas B (mw.const_mul b.h)
    have m₂ := fixedOutput_meas B mδ
    have b₁ := wBound.comp (observeRows B)
    have b₂ := δBound.comp (observeRows B)
    have i₁ : Integrable (fun x => (fixedOutput B (fun z => b.h*w z) x-b.h*a)^2)
        (repetitions (Fin N) (b.law a)) :=
      ((b₁.sub (UniformBound.const (b.h*a))).sq).integrable ((m₁.sub_const _).pow_const 2)
    have i₂ : Integrable (fun x => (fixedOutput B δ x-b.h*a)^2) (repetitions (Fin N) (b.law a)) :=
      ((b₂.sub (UniformBound.const (b.h*a))).sq).integrable ((m₂.sub_const _).pow_const 2)
    exact integral_mono i₁ i₂ (fun x => projected_normalization_loss_le b.hp
      (δ (observeRows B x)) (abs_le.mp ha))
  have h₁ := hmin (a := 1) (by norm_num)
  have h₂ := hmin (a := -1) (by norm_num)
  rw [mul_one] at h₁
  rw [mul_neg, mul_one] at h₂
  exact (mul_le_mul_of_nonneg_left hG (sq_nonneg b.h)).trans
    (hscale.ge.trans (div_le_div_of_nonneg_right (add_le_add h₁ h₂) (by norm_num)))

end
end V8.RealModel.TailBridge




open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false

namespace V8.RealModel.TailBridge
noncomputable section

theorem Safe.projected_individual_zero_risk {b : TailBridge} {l : ℝ} (hs : b.Safe l) :
    b.projectedIndividualRisk (b.projectedIndividualAction : (Fin 0 → ℝ) → ℝ) = 1 := by
  let _ := hs.prob (a := 1) (by norm_num)
  let _ := hs.prob (a := -1) (by norm_num)
  simp [projectedIndividualRisk,projectedIndividualAction]

/-- The zero-query case of the fixed comparison, including ambient dimension zero. -/
theorem projected_fixed_zero_risk {N : ℕ} {b : TailBridge}
    (hh : b.h ∈ Icc (-1:ℝ) 1) (hp : InBand b.h (1/2) (b.law 1))
    (hn : InBand (-b.h) (1/2) (b.law (-1))) :
    b.h^2 ≤ fixedMinimax N 0 (1/2) := by
  apply fixed_pair_lower_of_padded (Nat.zero_le N) hh hp hn
  intro B _ δ _ _
  let z : Fin 0 → ℝ := fun i => Fin.elim0 i
  have he (x : Fin N → ℝ) : fixedOutput B δ x = δ z := by
    unfold fixedOutput
    exact congrArg δ (Subsingleton.elim (observeRows B x) z)
  let _ := hp.1
  let _ := hn.1
  unfold squareRisk
  simp_rw [he]
  simp only [integral_const,probReal_univ,one_smul,sub_neg_eq_add]
  nlinarith only [sq_nonneg (δ z)]

end
end V8.RealModel.TailBridge


