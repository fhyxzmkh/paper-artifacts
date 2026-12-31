import V8Math.ProjectedWeightedTransport
import V8Math.ProjectedPairMoments
import V8Math.ProxyAverage

open Real MeasureTheory Set
open scoped Real Classical
set_option autoImplicit false
set_option maxHeartbeats 370000

namespace V8.RealModel
noncomputable section


theorem projected_exchange_weighted_moments {I : Type} [Fintype I] [DecidableEq I]
    {P : Measure ℝ} [IsProbabilityMeasure P] {s : ℝ → ℝ}
    (hs : CenterTerm P s) (h4 : FourthLp s P) (p : I → ℝ) {i j : I} (hij : i ≠ j) :
    let V := ∫ u, s u^2 ∂P
    let V₃ := ∫ u, s u^3 ∂P
    let V₄ := ∫ u, s u^4 ∂P
    let W (x : I → ℝ) := (s (x i)-s (x j))^2
    let L (x : I → ℝ) := ∑ k, p k*s (x k)
    let E := ∑ k : {k : I // ¬(k=i ∨ k=j)}, (p k.1)^2
    (∫ x, W x ∂repetitions I P) = 2*V ∧
      (∫ x, L x*W x ∂repetitions I P) = (p i+p j)*V₃ ∧
      (∫ x, L x^2*W x ∂repetitions I P) =
        (p i^2+p j^2)*(V₄+V^2)-4*p i*p j*V^2+2*E*V^2 ∧
      Integrable (fun x => W x) (repetitions I P) ∧
      Integrable (fun x => L x^2*W x) (repetitions I P) := by
  dsimp only
  let S (k : I) := k=i ∨ k=j
  let A := {k // S k}
  let B := {k // ¬ S k}
  let i₀ : A := ⟨i,Or.inl rfl⟩
  let j₀ : A := ⟨j,Or.inr rfl⟩
  let C (x : A → ℝ) := p i*s (x i₀)+p j*s (x j₀)
  let D (x : A → ℝ) := s (x i₀)-s (x j₀)
  let W (x : A → ℝ) := D x^2
  let R (x : B → ℝ) := ∑ k, p k.1*s (x k)
  let xA (x : I → ℝ) (k : A) := x k.1
  let xB (x : I → ℝ) (k : B) := x k.1
  let μ := repetitions I P
  let V := ∫ u, s u^2 ∂P
  let E := ∑ k : B, (p k.1)^2
  have hneq : i₀ ≠ j₀ := fun h => hij (congrArg Subtype.val h)
  have hsum (x : I → ℝ) : (∑ k, p k*s (x k)) = C (xA x)+R (xB x) :=
    projected_weighted_pair_sum p (fun k => s (x k)) hij
  have hmeanR : (∫ x, R x ∂repetitions B P) = 0 := by
    have hi (k : B) : Integrable (fun x : B → ℝ => p k.1*s (x k)) (repetitions B P) :=
      ((proxy_lp hs.lp k).integrable (by norm_num : (1:ENNReal) ≤ 2)).const_mul _
    change (∫ x, ∑ k : B, p k.1*s (x k) ∂repetitions B P) = 0
    rw [integral_finsetSum _ fun k _ => hi k]
    simp_rw [integral_const_mul,proxy_eval P hs.meas,hs.zero,mul_zero,Finset.sum_const_zero]
  let M (i _ : B) := p i.1
  have hR : R = proxyDiagonal M s := rfl
  have hRlp : MemLp R 2 (repetitions B P) := by
    rw [hR]
    exact proxy_diag_lp M hs
  have hR₂ : (∫ x, R x^2 ∂repetitions B P) = E*V := calc
    _ = ∫ x, (proxyDiagonal M s x)^2 ∂repetitions B P := by simp only [hR]
    _ = _ := proxy_diag_second M hs
  let PP := repetitions A P
  have hi := h4.comp (measurePreserving_eval (fun _ : A => P) i₀)
  have hj := h4.comp (measurePreserving_eval (fun _ : A => P) j₀)
  have hC₄ : FourthLp C PP := (hi.scale (p i)).add (hj.scale (p j))
  have hD₄ : FourthLp D PP := by
    have h := hi.add (hj.scale (-1))
    change FourthLp (fun x : A → ℝ => s (x i₀)+(-1)*s (x j₀)) PP at h
    simpa only [D,neg_one_mul,sub_eq_add_neg] using h
  have hW : Integrable W PP := hD₄.second.integrable_sq
  have hWC : Integrable (fun x => W x*C x) PP := hD₄.square.integrable_mul hC₄.second
  have hWC₂ : Integrable (fun x => W x*C x^2) PP := hD₄.square.integrable_mul hC₄.square
  have hpair := projected_pair_report_law (P := P) hneq
  have hraw := projected_pair_exchange_raw h4 hs.zero (p i) (p j)
  have mW : Measurable (fun q : ℝ × ℝ => (s q.1-s q.2)^2) :=
    ((hs.meas.comp measurable_fst).sub (hs.meas.comp measurable_snd)).pow_const 2
  have mC : Measurable (fun q : ℝ × ℝ => p i*s q.1+p j*s q.2) :=
    ((hs.meas.comp measurable_fst).const_mul _).add ((hs.meas.comp measurable_snd).const_mul _)
  have eW : (∫ x, W x ∂PP) = 2*V := (preserved_integral hpair mW).symm.trans hraw.1
  have eWC : (∫ x, W x*C x ∂PP) = (p i+p j)*(∫ u, s u^3 ∂P) :=
    (preserved_integral hpair (mW.mul mC)).symm.trans hraw.2.1
  have eWC₂ : (∫ x, W x*C x^2 ∂PP) =
      (p i^2+p j^2)*((∫ u, s u^4 ∂P)+V^2)-4*p i*p j*V^2 :=
    (preserved_integral hpair (mW.mul (mC.pow_const (2:ℕ)))).symm.trans hraw.2.2
  let RR := repetitions B P
  let e := MeasurableEquiv.piEquivPiSubtypeProd (fun _ : I => ℝ) S
  have he : MeasurePreserving e μ (PP.prod RR) :=
    measurePreserving_piEquivPiSubtypeProd (fun _ : I => P) S
  have hEq (x : I → ℝ) : e x = (xA x,xB x) := rfl
  obtain ⟨b₀,b₁,b₂,bW,bLW⟩ :=
    projected_weighted_prod_transport e he hEq hW hWC hWC₂ hRlp hmeanR
  have hDfull (x : I → ℝ) : W (xA x) = (s (x i)-s (x j))^2 := rfl
  simp only [hDfull] at b₀ b₁ b₂ bW bLW
  have h0 : (∫ x : I → ℝ, (s (x i)-s (x j))^2 ∂μ) = 2*V := b₀.trans eW
  have h1 : (∫ x : I → ℝ, (C (xA x)+R (xB x))*(s (x i)-s (x j))^2 ∂μ) =
      (p i+p j)*(∫ u, s u^3 ∂P) := b₁.trans eWC
  have h2 : (∫ x : I → ℝ, (C (xA x)+R (xB x))^2*(s (x i)-s (x j))^2 ∂μ) =
      (p i^2+p j^2)*((∫ u, s u^4 ∂P)+V^2)-4*p i*p j*V^2+2*E*V^2 := by
    rw [b₂,eWC₂,eW,hR₂]
    ring

  refine ⟨h0, ?_, ?_, bW, ?_⟩
  · simp_rw [hsum]
    exact h1
  · simp_rw [hsum]
    exact h2
  · simp_rw [hsum]
    exact bLW

end
end V8.RealModel
