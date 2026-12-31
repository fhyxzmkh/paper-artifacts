import V8Math.SignedTail
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_defect_product_bound
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {h : ℝ → ℝ} (hh : BandShape h) (F : ℝ × Ω → ℝ) (G B C : Ω → ℝ)
    (hf : Integrable (fun p => (h p.1-signStep p.1)*G p.2*F p) (standardG.prod P))
    (hf0 : Integrable (fun z => G z*F (0,z)) P)
    (hB : Integrable (fun z => |G z| * B z) P) (hC : Integrable (fun z => |G z| * C z) P)
    (hFC : ∀ x z, |F (x,z)-F (0,z)| ≤ B z*|x|+C z*x^2) :
    |∫ p, (h p.1-signStep p.1)*G p.2*F p ∂(standardG.prod P)| ≤
      (capBiasUnit*(1-shapeBias h))*(∫ z, |G z| * B z ∂P) +
        (∫ x, x^2*|h x-signStep x| ∂standardG)*(∫ z, |G z| * C z ∂P) := by
  let Δ := fun x => h x-signStep x
  let U := fun x => |x| * |Δ x|
  let V := fun x => x^2*|Δ x|
  let F₁ := fun p : ℝ × Ω => Δ p.1*G p.2*F p
  let F₀ := fun p : ℝ × Ω => Δ p.1*(G p.2*F (0,p.2))
  let FunB := fun p : ℝ × Ω => U p.1*(|G p.2| * B p.2)
  let FunC := fun p : ℝ × Ω => V p.1*(|G p.2| * C p.2)
  have hΔ := hh.int.sub sign_shape.int
  have hi0 : Integrable F₀ (standardG.prod P) := hΔ.mul_prod hf0
  have hi : Integrable (fun p => F₁ p-F₀ p) (standardG.prod P) := hf.sub hi0
  have hU : Integrable U standardG :=
    hh.delta_weight.mul_integrable hh.delta_meas (standardG_memLp.integrable (by norm_num)).abs
  have hV : Integrable V standardG :=
    hh.delta_weight.mul_integrable hh.delta_meas standardG_memLp.integrable_sq
  have hFB : Integrable FunB (standardG.prod P) := hU.mul_prod hB
  have hFC' : Integrable FunC (standardG.prod P) := hV.mul_prod hC
  have h₀ : (∫ p, F₀ p ∂(standardG.prod P)) = 0 := by
    unfold F₀
    rw [integral_prod_mul Δ (fun z => G z*F (0,z))]
    change (∫ x, h x-signStep x ∂standardG)*(∫ z, G z*F (0,z) ∂P) = _
    rw [integral_sub hh.int sign_shape.int,hh.zero,sign_shape.zero,sub_self,zero_mul]
  have hcent : (∫ p, F₁ p-F₀ p ∂(standardG.prod P)) =
      ∫ p, F₁ p ∂(standardG.prod P) := by
    rw [integral_sub (show Integrable F₁ (standardG.prod P) from hf) hi0,h₀,sub_zero]
  have hcmp (p : ℝ × Ω) : |F₁ p-F₀ p| ≤ FunB p+FunC p := by
    obtain ⟨x,z⟩ := p
    change |Δ x*G z*F (x,z)-Δ x*(G z*F (0,z))| ≤ _
    rw [show Δ x*G z*F (x,z)-Δ x*(G z*F (0,z)) = (Δ x*G z)*(F (x,z)-F (0,z)) by ring,
      abs_mul,abs_mul]
    calc
      _ ≤ (|Δ x| * |G z|)*(B z*|x|+C z*x^2) :=
        mul_le_mul_of_nonneg_left (hFC x z) (by positivity)
      _ = _ := by unfold FunB FunC U V; ring
  change |∫ p, F₁ p ∂(standardG.prod P)| ≤ _
  rw [← hcent]
  have hnorm := norm_integral_le_integral_norm (μ := standardG.prod P) (fun p => F₁ p-F₀ p)
  simp only [Real.norm_eq_abs] at hnorm
  refine hnorm.trans ((integral_mono hi.abs (hFB.add hFC') hcmp).trans ?_)
  simp only [Pi.add_apply]
  rw [integral_add hFB hFC']
  unfold FunB FunC
  rw [integral_prod_mul U (fun z => |G z| * B z),integral_prod_mul V (fun z => |G z| * C z),show (∫ x, U x ∂standardG) = capBiasUnit*(1-shapeBias h)
    from hh.delta_first]

end
end V8.RealModel
