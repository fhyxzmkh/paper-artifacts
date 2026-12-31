import V8Math.SignedCoeffBase
import V8Math.SignedProtocol
import V8Math.ShapeReflect
import V8Math.GainSites

open Real Set MeasureTheory ProbabilityTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

abbrev SignedInputs (n k : ℕ) := (Fin n → ℝ) × (Fin k → Fin 4 → ℝ)

def signedInputs {n k : ℕ} (μ : ℝ) (x : SignedSite n k → ℝ) : SignedInputs n k :=
  (fun i => x (.inl i)-μ,fun j i => x (.inr (j,i))-μ)

abbrev signedInputLaw (n k : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  (copies (shapeLaw ε h) n).prod (copies (SignedGroupLaw ε h) k)

theorem signed_inputs_preserving {P : Measure ℝ} [IsProbabilityMeasure P] {ε μ : ℝ}
    {h : ℝ → ℝ} [IsProbabilityMeasure (shapeLaw ε h)]
    (hm : MeasurePreserving (fun x => x-μ) P (shapeLaw ε h)) (n k : ℕ) :
    MeasurePreserving (signedInputs (n := n) (k := k) μ) (Measure.pi fun _ => P)
      (signedInputLaw n k ε h) := by
  let Q := shapeLaw ε h
  have h₁ := measurePreserving_pi (fun _ : SignedSite n k => P) (fun _ => Q)
    (f := fun _ x => x-μ) (fun _ => hm)
  have h₂ := measurePreserving_sumPiEquivProdPi (fun _ : SignedSite n k => Q)
  have h₃ := (MeasurePreserving.id (copies Q n)).prod (curry_law (Fin k) (Fin 4) Q)
  exact h₃.comp (h₂.comp h₁)

theorem signed_inputs_reflect {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) (n k : ℕ) :
    MeasurePreserving (MeasurableEquiv.neg (SignedInputs n k)) (signedInputLaw n k ε h)
      (signedInputLaw n k ε (reflectShape h)) := by
  let _ := hh.prob he
  let _ := hh.reflect.prob he
  have hp (j : ℕ) : MeasurePreserving (MeasurableEquiv.neg (Fin j → ℝ))
      (copies (shapeLaw ε h) j) (copies (shapeLaw ε (reflectShape h)) j) :=
    measurePreserving_pi (fun _ : Fin j => shapeLaw ε h) (fun _ => shapeLaw ε (reflectShape h))
      (f := fun _ => MeasurableEquiv.neg ℝ) (fun _ => shapeLaw_reflect hh he)
  have hg : MeasurePreserving (MeasurableEquiv.neg (Fin k → Fin 4 → ℝ))
      (copies (SignedGroupLaw ε h) k) (copies (SignedGroupLaw ε (reflectShape h)) k) :=
    measurePreserving_pi (fun _ : Fin k => SignedGroupLaw ε h)
      (fun _ => SignedGroupLaw ε (reflectShape h))
      (f := fun _ => MeasurableEquiv.neg (Fin 4 → ℝ)) (fun _ => hp 4)
  exact (hp n).prod hg

def signedAverage {Ω : Type} {m : ℕ} (f : Ω → ℝ) (z : Fin m → Ω) :=
  (∑ j, f (z j))/m

theorem signed_average_meas {Ω : Type} [MeasurableSpace Ω] {m : ℕ}
    {f : Ω → ℝ} (hm : Measurable f) : Measurable (signedAverage (m := m) f) := by
  unfold signedAverage
  exact (Finset.measurable_sum _ fun i _ => hm.comp (measurable_pi_apply i)).div_const _

theorem signed_average_lp {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) (m : ℕ) : MemLp (signedAverage (m := m) f) 2 (copies P m) := by
  change MemLp (fun z => signedAverage f z) 2 (copies P m)
  simp only [signedAverage,div_eq_mul_inv]
  exact (copies_sum_lp hf m).mul_const _

theorem signed_average_mean {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) (hm : Measurable f) {m : ℕ} (hm0 : 0 < m) :
    (∫ z, signedAverage f z ∂copies P m) = ∫ x, f x ∂P := by
  have he : (m:ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  simp only [signedAverage]
  rw [integral_div,copies_mean hm hf,mul_comm, mul_div_cancel_right₀ _ he]

theorem signed_average_affine_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {f : Ω → ℝ} (hf : MemLp f 2 P) (hm : Measurable f) {m : ℕ} (hm0 : 0 < m) (a b : ℝ) :
    (∫ z, (a+b*signedAverage f z)^2 ∂copies P m) =
      (a+b*(∫ x, f x ∂P))^2 +
      b^2*((∫ x, f x^2 ∂P)-(∫ x, f x ∂P)^2)/m := by
  have hb := (signed_average_lp hf m).const_mul b
  have hc : (m:ℝ) ≠ 0 := by exact_mod_cast hm0.ne'
  have he (z : Fin m → Ω) : a+b*signedAverage f z = b*signedAverage f z-(-a) := by ring
  simp_rw [he]
  rw [mean_sq_center hb]
  have hs : (∫ z, signedAverage f z ^ 2 ∂copies P m) =
      (m*(∫ x, f x^2 ∂P)+(m:ℝ)*(m-1)*(∫ x, f x ∂P)^2)/(m:ℝ)^2 := by
    simp only [signedAverage,div_pow]
    rw [integral_div,copies_second hm hf]
  simp only [mul_pow]
  rw [integral_const_mul,integral_const_mul,hs,signed_average_mean hf hm hm0]
  field_simp
  ring

theorem signed_product_noise_moment {Ω Γ : Type} [MeasurableSpace Ω] [MeasurableSpace Γ]
    {P : Measure Ω} {Q : Measure Γ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {e : Ω → ℝ} {F G : Γ → ℝ} (he : MemLp e 2 P) (hF : MemLp F 2 Q) (hG : MemLp G 2 Q)
    (h₀ : (∫ x, e x ∂P) = 0) :
    (∫ z, (F z.2+e z.1*G z.2)^2 ∂(P.prod Q)) =
      (∫ x, F x^2 ∂Q)+(∫ x, e x^2 ∂P)*(∫ x, G x^2 ∂Q) := by
  have hi : Integrable (fun z : Ω × Γ => F z.2 ^ 2) (P.prod Q) :=
    (measurePreserving_snd (μ := P)).integrable_comp_of_integrable hF.integrable_sq
  have hj := he.integrable_sq.mul_prod hG.integrable_sq
  have hk : Integrable (fun z : Ω × Γ => e z.1*(F z.2*G z.2)) (P.prod Q) :=
    (he.integrable (by norm_num)).mul_prod (hF.integrable_mul hG)
  have heq (z : Ω × Γ) : (F z.2+e z.1*G z.2)^2 =
      (F z.2 ^ 2 + e z.1 ^ 2 * G z.2 ^ 2) + 2*(e z.1*(F z.2*G z.2)) := by ring
  simp_rw [heq]
  have hl : Integrable (fun z : Ω × Γ => F z.2 ^ 2 + e z.1 ^ 2 * G z.2 ^ 2) (P.prod Q) :=
    hi.add hj
  rw [integral_add hl (hk.const_mul _),integral_add hi hj,integral_const_mul,
    integral_prod_mul (fun x => e x^2) (fun x => G x^2),
    integral_prod_mul e (fun x => F x*G x),h₀,zero_mul,mul_zero,add_zero,
    integral_fun_snd (fun x => F x^2),probReal_univ,one_smul]

end
end V8.RealModel
