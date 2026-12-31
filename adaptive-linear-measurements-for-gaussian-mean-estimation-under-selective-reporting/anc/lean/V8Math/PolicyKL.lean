import V8Math.AffinePolicy
import V8Math.LatentKL

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {I S T : Type} [Fintype I] [MeasurableSpace S] [MeasurableSpace T] {n : ℕ}
    {a : T → S} {L D : T → I → ℝ} {P : Measure T} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem vectorEnergy_int_scale (hi : Integrable (fun t => vectorEnergy (D t)) P) (c : ℝ) :
    Integrable (fun t => vectorEnergy (c • D t)) P := by
  simp_rw [vectorEnergy_scale]
  exact hi.const_mul _

namespace LinearPolicy

def noisyLaw (d : LinearPolicy I n S) (P : Measure T)
    (a : T → S) (L : T → I → ℝ) (s : ℝ) :=
  (P.prod (gaussianRows I)).map (d.transcript ∘ noisyInput a L s)

def policyCost (d : LinearPolicy I n S) (P : Measure T)
    (a : T → S) (L D : T → I → ℝ) (s : ℝ) :=
  ∫ p, vectorEnergy (pathProjection (d.realized (noisyInput a L s p)) (D p.1))
    ∂P.prod (gaussianRows I)

/-- No restriction on rank or on the common offset L. The latent variable
    can include the independent seed, which is part of both transcripts. -/
theorem reverse_kl (d : LinearPolicy I n S) (ma : Measurable a)
    (ml : Measurable L) (md : Measurable D) (hi : Integrable (fun t => vectorEnergy (D t)) P)
    (ρ : ℝ) {s : ℝ} (hs : 0 < s) :
    klDiv (d.noisyLaw P a L s) (d.noisyLaw P a (fun t => L t+ρ • D t) s) ≤
      ENNReal.ofReal (ρ^2/(2*s^2)*d.policyCost P a L D s) := by
  have mm := noisyInput_meas ma ml s
  have mhe : Measurable (fun t => (ρ/s) • D t) := by fun_prop
  have h := latent_kl (d.realized_meas.comp mm) mhe
    (fun t => (d.adaptive (a t)).affine (L t) s) (vectorEnergy_int_scale hi _)
    (d.transcript_meas.comp mm) (d.noisy_agree a L s)
  have he : (fun p : T × (I → ℝ) => (d.transcript ∘ noisyInput a L s) (p.1,p.2+(ρ/s) • D p.1)) =
      d.transcript ∘ noisyInput a (fun t => L t+ρ • D t) s := by
    funext p
    dsimp only [Function.comp_apply,noisyInput]
    rw [smul_add,smul_smul,mul_div_cancel₀ _ hs.ne',add_comm (s • p.2),add_assoc]
  rw [he] at h
  simp only [effectiveShift,pathProjection_scale,vectorEnergy_scale,integral_const_mul] at h
  unfold noisyLaw policyCost
  refine h.trans_eq ?_
  apply congrArg ENNReal.ofReal
  dsimp only [Function.comp_apply]
  ring

theorem cost_contract (d : LinearPolicy I n S) (ma : Measurable a)
    (ml : Measurable L) (md : Measurable D) (hi : Integrable (fun t => vectorEnergy (D t)) P)
    (s : ℝ) : d.policyCost P a L D s ≤ ∫ t, vectorEnergy (D t) ∂P := by
  have he := effectiveEnergy_int (d.realized_meas.comp (noisyInput_meas ma ml s)) md hi
  have ht := hi.comp_fst (gaussianRows I)
  unfold policyCost
  refine (integral_mono he ht (fun p => pathProjection_contract _ _)).trans_eq ?_
  rw [integral_prod _ ht]
  simp

end LinearPolicy

end
end V8.RealModel
