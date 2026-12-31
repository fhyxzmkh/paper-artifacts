import V8Math.ProjectedResponse
import V8Math.ProjectedThreshold
import V8Math.ProjectedOffConditional

open Real MeasureTheory Set
open scoped Real Interval
set_option autoImplicit false
set_option maxHeartbeats 350000

namespace V8.RealModel
noncomputable section

private theorem projected_response_global_bound {θ ψ : ℝ} {P : Measure ℝ} {ρ s : ℝ → ℝ}
    (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (mρ : Measurable ρ) (ms : Measurable s)
    (hi : Integrable (fun x => ρ x*s x) P) (t z : ℝ) :
    |projectedResponse θ ψ P ρ s t z| ≤ (64/27)*∫ x, |ρ x*s x| ∂P := by
  let f (x : ℝ) := ρ x*s x*projectedCurvature θ ψ (z+t*s x)
  have hc : Continuous (projectedCurvature θ ψ) := continuous_iff_continuousAt.mpr
    fun x => (projected_curvature_deriv θ ψ x).continuousAt
  have hF : Measurable f :=
    (mρ.mul ms).mul (hc.measurable.comp ((ms.const_mul t).const_add z))
  have hb (x : ℝ) : |f x| ≤ (64/27)*|ρ x*s x| := by
    unfold f
    rw [abs_mul,abs_of_pos (projected_curvature_pos θ ψ _),mul_comm (64/27)]
    exact mul_le_mul_of_nonneg_left (projected_curvature_le hθ hψ _) (abs_nonneg _)
  have hf : Integrable f P := (hi.abs.const_mul _).mono' hF.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hb x)
  have h := integral_mono hf.abs (hi.abs.const_mul (64/27)) hb
  rw [integral_const_mul] at h
  have hn : |∫ x, f x ∂P| ≤ ∫ x, |f x| ∂P := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm f
  exact hn.trans h

/-- A response test restricted to the active layer of one column. -/
def projectedResponseLayer {Ω : Type} (P : Measure ℝ) (θ ψ : ℝ) (ρ s : ℝ → ℝ)
    (q : ℝ) (U z : Ω → ℝ) (t : ℝ) (x : Ω) :=
  (Iic q).indicator (fun t => U x*projectedResponse θ ψ P ρ s t (z x)) t

private theorem projected_bounded_response_layer_integrable {Ω : Type}
    [MeasurableSpace Ω] {Q : Measure Ω} [SFinite Q] {r : ℝ → ℝ → ℝ}
    (q : ℝ) {U z : Ω → ℝ} (hu : Measurable U) (hUi : Integrable U Q) (hz : Measurable z)
    (mr : Measurable (Function.uncurry r)) {A : ℝ} (hA : ∀ t x, |r t x| ≤ A) :
    Integrable (fun u : ℝ × Ω => (Iic q).indicator (fun t => U u.2*r t (z u.2)) u.1)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod Q) := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let F (u : ℝ × Ω) := U u.2*r u.1 (z u.2)
  let D (u : ℝ × Ω) := A*|U u.2|
  have mF : Measurable F :=
    (hu.comp measurable_snd).mul (mr.comp (measurable_fst.prodMk (hz.comp measurable_snd)))
  have hD₀ : Integrable (fun x => A*|U x|) Q := hUi.abs.const_mul A
  have hD : Integrable D (ν.prod Q) :=
    hD₀.comp_snd (volume.restrict (Ioc (0:ℝ) 1))
  have hnorm (u : ℝ × Ω) : ‖F u‖ ≤ D u := by
    unfold F D
    rw [Real.norm_eq_abs,abs_mul,mul_comm A]
    exact mul_le_mul_of_nonneg_left (hA _ _) (abs_nonneg _)
  have hF : Integrable F (ν.prod Q) :=
    hD.mono' mF.aestronglyMeasurable (ae_of_all _ hnorm)
  have hIc : MeasurableSet {u : ℝ × Ω | u.1 ∈ Iic q} := measurableSet_Iic.preimage measurable_fst
  exact hF.indicator hIc

theorem projected_response_layer_integrable {Ω : Type} [MeasurableSpace Ω]
    {Q : Measure Ω} [SFinite Q] {P : Measure ℝ} [IsProbabilityMeasure P]
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    {s ρ : ℝ → ℝ} (hs : CenterTerm P s) (hρ : CenterTerm P ρ)
    (q : ℝ) {U z : Ω → ℝ} (hu : Measurable U) (hUi : Integrable U Q) (hz : Measurable z) :
    Integrable (fun u : ℝ × Ω => projectedResponseLayer P θ ψ ρ s q U z u.1 u.2)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod Q) :=
  projected_bounded_response_layer_integrable q hu hUi hz
    (projected_response_continuous hθ hψ hρ.meas hs.meas (hρ.lp.integrable_mul hs.lp)).measurable
    (projected_response_global_bound hθ hψ hρ.meas hs.meas (hρ.lp.integrable_mul hs.lp))

/-- The off-diagonal conditional response on the active layer of one column. -/
def projectedOffLayer {I J : Type} [Fintype I] [Fintype J] (B : J → I → ℝ)
    (P : Measure ℝ) (θ ψ y : ℝ) (s ρ v : ℝ → ℝ) (i : I) :=
  projectedResponseLayer P θ ψ ρ s (leverage B i) (projectedOffVelocity B v i)
    (fun x => proxyDiagonal (gramEntry B) s x+y-leverage B i*s (x i))

theorem projected_off_layer_joint_integrable {I J : Type} [Fintype I] [Fintype J]
    {P : Measure ℝ} [IsProbabilityMeasure P] (B : J → I → ℝ)
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    {s ρ v : ℝ → ℝ} (hs : CenterTerm P s) (hρ : CenterTerm P ρ) (hv : CenterTerm P v)
    (y : ℝ) (i : I) :
    Integrable (fun z : ℝ × (I → ℝ) => projectedOffLayer B P θ ψ y s ρ v i z.1 z.2)
      ((volume.restrict (Ioc (0:ℝ) 1)).prod (repetitions I P)) := by
  have hu : Measurable (projectedOffVelocity B v i) := Finset.measurable_sum _ fun j _ =>
    (hv.meas.comp (measurable_pi_apply j)).const_mul _
  have hz : Measurable (fun x => proxyDiagonal (gramEntry B) s x+y-leverage B i*s (x i)) :=
    ((Finset.measurable_sum _ fun j _ =>
      (hs.meas.comp (measurable_pi_apply j)).const_mul (gramEntry B j j)).add_const y).sub
      ((hs.meas.comp (measurable_pi_apply i)).const_mul _)
  exact projected_response_layer_integrable hθ hψ hs hρ (leverage B i) hu
    ((projected_off_velocity_lp (B := B) hv i).integrable (by norm_num)) hz

theorem projected_off_conditional_layer {n : ℕ} {J : Type} [Fintype J] {P : Measure ℝ}
    [IsProbabilityMeasure P] {B : J → Fin (n+1) → ℝ} (ho : OrthoRows B)
    {θ ψ : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    {s ρ v : ℝ → ℝ} (hs : CenterTerm P s) (hρ : CenterTerm P ρ) (hv : CenterTerm P v)
    (y : ℝ) (i : Fin (n+1)) :
    (∫ x, projectedOffVelocity B v i x*ρ (x i)*
      projectedKernelSlope θ ψ (proxyDiagonal (gramEntry B) s x+y) ∂repetitions (Fin (n+1)) P) =
      ∫ t in (0:ℝ)..1, ∫ x, projectedOffLayer B P θ ψ y s ρ v i t x ∂repetitions (Fin (n+1)) P := by
  let ν := volume.restrict (Ioc (0:ℝ) 1)
  let μ := repetitions (Fin (n+1)) P
  let G (z : ℝ × (Fin (n+1) → ℝ)) := projectedOffLayer B P θ ψ y s ρ v i z.1 z.2
  have hG : Integrable G (ν.prod μ) := projected_off_layer_joint_integrable B hθ hψ hs hρ hv y i
  rw [projected_off_conditional_column B hθ hψ hs hρ hv i y,intervalIntegral.integral_of_le zero_le_one]
  change (∫ x, projectedOffVelocity B v i x*(∫ t in (0:ℝ)..leverage B i, projectedResponse θ ψ P ρ s t
    (proxyDiagonal (gramEntry B) s x+y-leverage B i*s (x i))) ∂μ) = ∫ t, ∫ x, G (t,x) ∂μ ∂ν
  rw [← integral_prod G hG,integral_prod_symm G hG]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  let u := projectedOffVelocity B v i x
  let z := proxyDiagonal (gramEntry B) s x+y-leverage B i*s (x i)
  let f (t : ℝ) := projectedResponse θ ψ P ρ s t z
  change u*(∫ t in (0:ℝ)..leverage B i, f t) =
    ∫ t, (Iic (leverage B i)).indicator (fun t => u*f t) t ∂ν
  unfold ν
  rw [projected_integral_cutoff (leverage_range ho i),intervalIntegral.integral_const_mul]

end
end V8.RealModel
