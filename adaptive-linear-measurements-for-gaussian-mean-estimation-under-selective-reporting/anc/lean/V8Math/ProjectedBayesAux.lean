import V8Math.ProjectedIndividualOptimal
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import V8Math.ProxyAverage
import V8Math.CopiesFourth
import V8Math.ProjectedScoreError


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace V8.RealModel.TailBridge
noncomputable section

def projectedGeometricDensity (b : TailBridge) (x : ℝ) :=
  √(b.pdf 1 x*b.pdf (-1) x)

def projectedAffinity (b : TailBridge) := ∫ x, b.projectedGeometricDensity x

def projectedGeometricLaw (b : TailBridge) :=
  volume.withDensity (fun x => ENNReal.ofReal (b.projectedGeometricDensity x/b.projectedAffinity))

theorem projected_geometric_density_continuous (b : TailBridge) :
    Continuous b.projectedGeometricDensity :=
  continuous_sqrt.comp ((b.pdf_cont 1).mul (b.pdf_cont (-1)))

variable {b : TailBridge} {l : ℝ} (hs : b.Safe l)
include hs

theorem Safe.projected_geometric_density_integrable : Integrable b.projectedGeometricDensity := by
  have hi : Integrable (fun x => (b.pdf 1 x+b.pdf (-1) x)/2) :=
    ((b.pdf_int 1).add (b.pdf_int (-1))).div_const _
  refine hi.mono' (b.projected_geometric_density_continuous.measurable.aestronglyMeasurable)
    (ae_of_all _ fun x => ?_)
  have hp := hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) x
  have hq := hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) x
  rw [Real.norm_eq_abs,projectedGeometricDensity,abs_of_nonneg (sqrt_nonneg _),sqrt_mul hp.le]
  nlinarith only [sq_nonneg (√(b.pdf 1 x)-√(b.pdf (-1) x)),sq_sqrt hp.le,sq_sqrt hq.le]

theorem Safe.projected_affinity_pos : 0 < b.projectedAffinity := by
  have hpos (x : ℝ) : 0 < b.projectedGeometricDensity x :=
    sqrt_pos_of_pos (mul_pos (hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) x)
      (hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) x))
  have hSupport : Function.support b.projectedGeometricDensity = univ := by
    ext x
    simp [Function.mem_support, (hpos x).ne']
  unfold projectedAffinity
  rw [integral_pos_iff_support_of_nonneg (fun x => (hpos x).le)
      hs.projected_geometric_density_integrable,hSupport]
  simp

theorem Safe.projected_geometric_prob : IsProbabilityMeasure b.projectedGeometricLaw := by
  constructor
  unfold projectedGeometricLaw
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (hs.projected_geometric_density_integrable.div_const _)
      (ae_of_all _ fun _ => div_nonneg (sqrt_nonneg _) hs.projected_affinity_pos.le),
    integral_div]
  change ENNReal.ofReal (b.projectedAffinity/b.projectedAffinity) = 1
  rw [div_self hs.projected_affinity_pos.ne',ENNReal.ofReal_one]

omit hs in
theorem projected_geometric_density_even (b : TailBridge) (x : ℝ) :
    b.projectedGeometricDensity (-x) = b.projectedGeometricDensity x := by
  simp only [projectedGeometricDensity,b.pdf_neg,neg_neg,mul_comm (b.pdf (-1) x)]

private theorem Safe.projected_individual_geom_point {I : Type} [Fintype I] (x : I → ℝ) :
    (b.projectedIndividualAction x-1)^2*iidPDF I (b.pdf 1) x +
      (b.projectedIndividualAction x+1)^2*iidPDF I (b.pdf (-1)) x =
        2*iidPDF I b.projectedGeometricDensity x / cosh (∑ i, b.projectedLogRatio (x i)) := by
  let P := iidPDF I (b.pdf 1) x
  let Q := iidPDF I (b.pdf (-1)) x
  let S := ∑ i, b.projectedLogRatio (x i)
  let v := b.projectedIndividualAction x
  have hp : 0 < P := Finset.prod_pos fun j _ => hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) (x j)
  have hq : 0 < Q := Finset.prod_pos fun j _ => hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) (x j)
  have hpq : 0 < P+Q := add_pos hp hq
  have hv : v = (P-Q)/(P+Q) := hs.projected_individual_action_ratio x
  have hv' : v ∈ Ioo (-1:ℝ) 1 := ⟨neg_one_lt_tanh S,tanh_lt_one S⟩
  have hcosh : cosh S = 1/√(1-v^2) := by
    have h := cosh_artanh hv'
    rwa [show artanh v = S from artanh_tanh S] at h
  have hroot : √(1-v^2) = 2*√(P*Q)/(P+Q) := by
    apply (sq_eq_sq₀ (sqrt_nonneg _) (div_nonneg (by positivity) hpq.le)).mp
    rw [sq_sqrt (sub_nonneg.mpr ((sq_lt_one_iff_abs_lt_one v).mpr (abs_lt.mpr hv')).le),
      div_pow,mul_pow,sq_sqrt (mul_nonneg hp.le hq.le),hv]
    field_simp [hpq.ne']
    ring
  have hgeom : iidPDF I b.projectedGeometricDensity x = √(P*Q) := by
    unfold P Q iidPDF projectedGeometricDensity
    rw [← Finset.prod_mul_distrib,Real.sqrt_prod Finset.univ
      (hx := fun j _ => mul_nonneg (hs.pdf_pos (by norm_num : |(1:ℝ)| ≤ 1) (x j)).le
        (hs.pdf_pos (by norm_num : |(-1:ℝ)| ≤ 1) (x j)).le)]
  change (v-1)^2*P+(v+1)^2*Q = 2*iidPDF I b.projectedGeometricDensity x/cosh S
  rw [hgeom,hcosh,hroot,hv,div_div_eq_mul_div]
  field_simp [hpq.ne', (sqrt_pos_of_pos (mul_pos hp hq)).ne']
  rw [sq_sqrt (mul_nonneg hp.le hq.le)]
  ring

/-- The exact equal-prior Bayes risk as an affinity power times the sech average. -/
theorem Safe.projected_individual_bayes_geometric {I : Type} [Fintype I] :
    b.projectedIndividualRisk (b.projectedIndividualAction : (I → ℝ) → ℝ) =
      b.projectedAffinity^(Fintype.card I) *
      ∫ x, (cosh (∑ i, b.projectedLogRatio (x i)))⁻¹ ∂repetitions I b.projectedGeometricLaw := by
  let v := (b.projectedIndividualAction : (I → ℝ) → ℝ)
  let P := b.law 1
  let Q := b.law (-1)
  let f := iidPDF I (b.pdf 1)
  let g := iidPDF I (b.pdf (-1))
  let k (x : I → ℝ) := (cosh (∑ i, b.projectedLogRatio (x i)))⁻¹
  have hp : |(1:ℝ)| ≤ 1 := by norm_num
  have hq : |(-1:ℝ)| ≤ 1 := by norm_num
  let _ : IsProbabilityMeasure P := hs.prob hp
  let _ : IsProbabilityMeasure Q := hs.prob hq
  let _ : IsProbabilityMeasure b.projectedGeometricLaw := hs.projected_geometric_prob
  have vm : Measurable v := hs.projected_individual_action_measurable
  have hv (R : Measure ℝ) [IsProbabilityMeasure R] : MemLp v 2 (repetitions I R) :=
    MemLp.of_bound vm.aestronglyMeasurable 1 (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      exact abs_le.mpr (b.projected_individual_action_range x))
  have hpi : Integrable (fun x => (v x-1)^2) (repetitions I P) :=
    ((hv P).sub (memLp_const 1)).integrable_sq
  have hqi : Integrable (fun x => (v x+1)^2) (repetitions I Q) :=
    ((hv Q).add (memLp_const 1)).integrable_sq
  have hf := density_change_variables measurable_id (iid_volume_density I (hs.density hp))
    ((vm.sub_const 1).pow_const 2) hpi
  have hg := density_change_variables measurable_id (iid_volume_density I (hs.density hq))
    ((vm.add_const 1).pow_const 2) hqi
  have hf' := hf.2
  have hg' := hg.2
  simp only [Function.comp_apply,id_eq] at hf' hg'
  have hshape : ProjectedDensity id b.projectedGeometricLaw volume
      (fun x => b.projectedGeometricDensity x/b.projectedAffinity) :=
    ⟨b.projected_geometric_density_continuous.measurable.div_const _,
      fun _ => div_nonneg (sqrt_nonneg _) hs.projected_affinity_pos.le,
      by rw [Measure.map_id,projectedGeometricLaw]⟩
  have km : Measurable k :=
    (Real.continuous_cosh.measurable.comp (Finset.measurable_sum _ fun i _ =>
      hs.projected_log_ratio_continuous.measurable.comp (measurable_pi_apply i))).inv
  have hconst (x : I → ℝ) :
      (iidPDF I (fun u => b.projectedGeometricDensity u/b.projectedAffinity) x) =
        (iidPDF I b.projectedGeometricDensity x)/b.projectedAffinity^(Fintype.card I) := by
    simp only [iidPDF,Finset.prod_div_distrib,Finset.prod_const,Finset.card_univ]
  change ((∫ x, (v x-1)^2 ∂repetitions I P) + (∫ x, (v x+1)^2 ∂repetitions I Q))/2 =
    b.projectedAffinity^(Fintype.card I) * ∫ x, k x ∂repetitions I b.projectedGeometricLaw
  rw [hf',hg',← integral_add hf.1 hg.1,iid_expect hshape km,← integral_const_mul]
  have hc : b.projectedAffinity^(Fintype.card I) ≠ 0 := (pow_pos hs.projected_affinity_pos _).ne'
  have he (x : I → ℝ) : (v x-1)^2*f x+(v x+1)^2*g x =
      2*(b.projectedAffinity^(Fintype.card I) *
        (k x*iidPDF I (fun u => b.projectedGeometricDensity u/b.projectedAffinity) x)) := by
    rw [hconst]
    change (b.projectedIndividualAction x-1)^2*f x+(b.projectedIndividualAction x+1)^2*g x = _
    rw [hs.projected_individual_geom_point x]
    unfold k
    field_simp [hc,(cosh_pos _).ne']
  change (∫ x, (v x-1)^2*f x+(v x+1)^2*g x)/2 =
    ∫ x, b.projectedAffinity^(Fintype.card I)*(k x*iidPDF I
      (fun u => b.projectedGeometricDensity u/b.projectedAffinity) x)
  simp_rw [he]
  rw [integral_const_mul]
  ring

end
end V8.RealModel.TailBridge



open Real Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 260000

namespace V8.RealModel
noncomputable section

private theorem projected_nonnegative_from_deriv {f g : ℝ → ℝ}
    (hd : ∀ x, HasDerivAt f (g x) x) (h₀ : 0 ≤ f 0) (hg : ∀ x, 0 ≤ x → 0 ≤ g x) :
    ∀ x, 0 ≤ x → 0 ≤ f x := by
  have hC : Continuous f := continuous_iff_continuousAt.mpr fun x => (hd x).continuousAt
  have hm : MonotoneOn f (Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici _) hC.continuousOn
      (fun x _ => (hd x).differentiableAt.differentiableWithinAt)
      (fun x hx => by rw [(hd x).deriv]; exact hg x (interior_subset hx))
  exact fun x hx => h₀.trans (hm (mem_Ici.mpr le_rfl) hx hx)

/-- The pointwise rational lower bound used for the individual Bayes risk. -/
theorem projected_sech_lower (x : ℝ) :
    1-x^2/2+5*x^4/(24+10*x^2) ≤ (cosh x)⁻¹ := by
  let f (u : ℝ) := 1+5*u^2/12-(1-u^2/12)*cosh u
  let f₁ (u : ℝ) := 5*u/6+u/6*cosh u-(1-u^2/12)*sinh u
  let f₂ (u : ℝ) := 5/6-(5/6-u^2/12)*cosh u+u/3*sinh u
  let f₃ (u : ℝ) := u/2*cosh u-(1/2-u^2/12)*sinh u
  let f₄ (u : ℝ) := (2*u/3)*sinh u+(u^2/12)*cosh u
  have hx₁ (u : ℝ) : HasDerivAt (fun t : ℝ => t^2/12) (u/6) u := by
    have h := ((hasDerivAt_id u).pow 2).div_const 12
    convert h using 1
    · rfl
    · simp only [id_eq,Nat.reduceSub,pow_one,Nat.cast_ofNat,mul_one]
      ring
  have hx₂ (u q : ℝ) : HasDerivAt (fun t : ℝ => t/q) (1/q) u :=
    (hasDerivAt_id u).div_const q
  have hd₀ (u : ℝ) : HasDerivAt f (f₁ u) u := by
    have h := ((hx₁ u).const_mul 5).const_add 1 |>.sub
      (((hx₁ u).const_sub 1).mul (hasDerivAt_cosh u))
    convert h using 1
    · funext v
      unfold f
      simp only [Pi.sub_apply,Pi.mul_apply]
      ring
    · unfold f₁
      ring
  have hd₁ (u : ℝ) : HasDerivAt f₁ (f₂ u) u := by
    have h := (((hx₂ u 6).const_mul 5).add ((hx₂ u 6).mul (hasDerivAt_cosh u))).sub
      (((hx₁ u).const_sub 1).mul (hasDerivAt_sinh u))
    convert h using 1
    · funext v
      unfold f₁
      simp only [Pi.sub_apply,Pi.add_apply,Pi.mul_apply]
      ring
    · unfold f₂
      ring
  have hd₂ (u : ℝ) : HasDerivAt f₂ (f₃ u) u := by
    have h := ((hasDerivAt_const u (5/6:ℝ)).sub
      (((hx₁ u).const_sub (5/6)).mul (hasDerivAt_cosh u))).add
      ((hx₂ u 3).mul (hasDerivAt_sinh u))
    convert h using 1
    unfold f₃
    ring
  have hd₃ (u : ℝ) : HasDerivAt f₃ (f₄ u) u := by
    have h := ((hx₂ u 2).mul (hasDerivAt_cosh u)).sub
      (((hx₁ u).const_sub (1/2)).mul (hasDerivAt_sinh u))
    convert h using 1
    unfold f₄
    ring
  have h₄ (u : ℝ) (hu : 0 ≤ u) : 0 ≤ f₄ u := by
    unfold f₄
    exact add_nonneg (mul_nonneg (by positivity) (sinh_nonneg_iff.mpr hu)) (by positivity)
  have h₃ := projected_nonnegative_from_deriv hd₃ (by norm_num [f₃]) h₄
  have h₂ := projected_nonnegative_from_deriv hd₂ (by norm_num [f₂]) h₃
  have h₁ := projected_nonnegative_from_deriv hd₁ (by norm_num [f₁]) h₂
  have h₀ := projected_nonnegative_from_deriv hd₀ (by norm_num [f]) h₁
  have hfe : f x = f |x| := by
    unfold f
    rw [sq_abs,cosh_abs]
  have hExact : (1-x^2/12)*cosh x ≤ 1+5*x^2/12 := by
    exact sub_nonneg.mp (show (0:ℝ) ≤ f x by rw [hfe]; exact h₀ _ (abs_nonneg _))
  have hDen : 0 < (1:ℝ)+5*x^2/12 := by positivity
  have hCos : 0 < cosh x := cosh_pos x
  have hFrac : (1-x^2/12)/(1+5*x^2/12) ≤ (cosh x)⁻¹ := by
    rw [← one_div]
    apply (div_le_div_iff₀ hDen hCos).mpr
    simpa only [one_mul] using hExact
  have hAlg : 1-x^2/2+5*x^4/(24+10*x^2) = (1-x^2/12)/(1+5*x^2/12) := by
    field_simp
    ring
  exact hAlg.le.trans hFrac

end
end V8.RealModel


open Real MeasureTheory
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 320000

namespace V8.RealModel
noncomputable section

/-- The Cauchy--Schwarz moment lower bound for the expected reciprocal cosh. -/
theorem projected_expected_sech_lower {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : Ω → ℝ} (mX : Measurable X)
    (h₂ : Integrable (fun x => X x^2) P) (h₄ : Integrable (fun x => X x^4) P)
    (h₆ : Integrable (fun x => X x^6) P)
    {U₂ L₄ U₆ : ℝ} (hL : 0 < L₄)
    (hU₂ : (∫ x, X x^2 ∂P) ≤ U₂) (hL₄ : L₄ ≤ ∫ x, X x^4 ∂P)
    (hU₆ : (∫ x, X x^6 ∂P) ≤ U₆) :
    1-U₂/2+5*L₄^2/(24*L₄+10*U₆) ≤ ∫ x, (cosh (X x))⁻¹ ∂P := by
  let T (x : Ω) := 24+10*X x^2
  let A (x : Ω) := X x^2/√(T x)
  let B (x : Ω) := X x^2*√(T x)
  let v₄ := ∫ x, X x^4 ∂P
  let v₆ := ∫ x, X x^6 ∂P
  have hT (x : Ω) : 0 < T x := by unfold T; positivity
  have mT : Measurable T := ((mX.pow_const (2:ℕ)).const_mul 10).const_add 24
  have mR : Measurable (fun x => √(T x)) := continuous_sqrt.measurable.comp mT
  have hA (x : Ω) : A x^2 = X x^4/T x := by unfold A; rw [div_pow,← pow_mul,sq_sqrt (hT x).le]
  have hB (x : Ω) : B x^2 = 24*X x^4+10*X x^6 := by
    unfold B
    rw [mul_pow,sq_sqrt (hT x).le]
    unfold T
    ring
  have hAB (x : Ω) : A x*B x = X x^4 := by
    unfold A B
    field_simp [(sqrt_pos.mpr (hT x)).ne']
  have hiA : Integrable (fun x => A x^2) P := by
    refine (h₄.div_const 24).mono'
      (((mX.pow_const (2:ℕ)).div mR).pow_const (2:ℕ)).aestronglyMeasurable
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),hA]
    exact div_le_div_of_nonneg_left (by positivity) (by norm_num)
      (le_add_of_nonneg_right (mul_nonneg (by norm_num) (sq_nonneg _)))
  have hiB : Integrable (fun x => B x^2) P := by
    simp_rw [hB]
    exact (h₄.const_mul 24).add (h₆.const_mul 10)
  have hAlp : MemLp A 2 P :=
    (memLp_two_iff_integrable_sq ((mX.pow_const (2:ℕ)).div mR).aestronglyMeasurable).mpr hiA
  have hBlp : MemLp B 2 P :=
    (memLp_two_iff_integrable_sq ((mX.pow_const (2:ℕ)).mul mR).aestronglyMeasurable).mpr hiB
  have hCA := integral_cauchy hAlp hBlp
  change |∫ x, A x*B x ∂P| ≤ √(∫ x, A x^2 ∂P)*√(∫ x, B x^2 ∂P) at hCA
  have hBint : (∫ x, B x^2 ∂P) = 24*v₄+10*v₆ := by
    simp_rw [hB]
    rw [integral_add (h₄.const_mul 24) (h₆.const_mul 10),integral_const_mul,integral_const_mul]
  simp_rw [hAB,hBint] at hCA
  have hv₄ : 0 < v₄ := hL.trans_le hL₄
  have hv₆ : 0 ≤ v₆ := integral_nonneg fun x => by positivity
  have hh : 0 < 24*v₄+10*v₆ := by positivity
  have hSA : 0 ≤ ∫ x, A x^2 ∂P := integral_nonneg fun _ => sq_nonneg _
  have hCAsq : v₄^2 ≤ (∫ x, A x^2 ∂P)*(24*v₄+10*v₆) := by
    have h := pow_le_pow_left₀ (abs_nonneg _) hCA 2
    rw [sq_abs,mul_pow,sq_sqrt hSA,sq_sqrt hh.le] at h
    exact h
  have hMv : L₄^2/(24*L₄+10*U₆) ≤ v₄^2/(24*v₄+10*v₆) := by
    have hD : 0 < 24*L₄+10*U₆ := by have := hv₆.trans hU₆; positivity
    apply (div_le_div_iff₀ hD hh).mpr
    have hlow : 0 ≤ L₄*v₄*(v₄-L₄) := mul_nonneg (mul_nonneg hL.le hv₄.le) (sub_nonneg.mpr hL₄)
    have hhigh := mul_le_mul (pow_le_pow_left₀ hL.le hL₄ 2) hU₆ hv₆ (sq_nonneg v₄)
    nlinarith only [hlow,hhigh]
  have hLA : L₄^2/(24*L₄+10*U₆) ≤ ∫ x, A x^2 ∂P :=
    hMv.trans ((div_le_iff₀ hh).mpr hCAsq)
  have hR : Integrable (fun x => (cosh (X x))⁻¹) P := by
    refine Integrable.of_bound
      (Real.continuous_cosh.measurable.comp mX).inv.aestronglyMeasurable 1
        (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr (cosh_pos _).le)]
    exact inv_le_one_of_one_le₀ (one_le_cosh _)
  have hLS : Integrable (fun x => 1-(1/2)*X x^2) P := (integrable_const _).sub (h₂.const_mul _)
  have hComb : Integrable (fun x => 1-(1/2)*X x^2+5*A x^2) P := hLS.add (hiA.const_mul _)
  have hPoint (x : Ω) : 1-(1/2)*X x^2+5*A x^2 ≤ (cosh (X x))⁻¹ := by
    rw [hA,← mul_div_assoc,show (1/2:ℝ)*X x^2 = X x^2/2 by ring]
    exact projected_sech_lower (X x)
  have hI := integral_mono hComb hR hPoint
  rw [integral_add hLS (hiA.const_mul 5),integral_sub (integrable_const _) (h₂.const_mul _),
    integral_const,probReal_univ,one_smul,integral_const_mul,integral_const_mul] at hI
  have hLhs := add_le_add (sub_le_sub_left (div_le_div_of_nonneg_right hU₂ (by norm_num : 0 ≤ (2:ℝ))) 1)
    (mul_le_mul_of_nonneg_left hLA (by norm_num : 0 ≤ (5:ℝ)))
  have hRhs : 1-(∫ x, X x^2 ∂P)/2+5*(∫ x, A x^2 ∂P) ≤ ∫ x, (cosh (X x))⁻¹ ∂P := by
    convert hI using 1; ring
  convert hLhs.trans hRhs using 1; ring

end
end V8.RealModel


open MeasureTheory ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel
noncomputable section

theorem projected_power_integrable {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 6 P) {j : ℕ} (hj : j ≤ 6) :
    Integrable (fun x => f x^j) P := by
  have hCast : (j : ENNReal) ≤ 6 := by exact_mod_cast hj
  have hi := (hf.mono_exponent hCast).integrable_norm_pow'
  exact hi.mono' (hf.aestronglyMeasurable.pow j) (Filter.Eventually.of_forall fun x => by
    rw [Real.norm_eq_abs,abs_pow,Real.norm_eq_abs])

theorem projected_fourth_from_sixth {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsFiniteMeasure P] {f : Ω → ℝ} (hf : MemLp f 6 P) : FourthLp f P := by
  refine ⟨hf.mono_exponent (by norm_num),?_⟩
  apply (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.pow 2)).mpr
  change Integrable (fun x => (f x^2)^2) P
  simpa only [← pow_mul,show (2:ℕ)*2 = 4 from rfl] using projected_power_integrable hf (j := 4) (by decide)

private theorem projected_product_sixth {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
    {P : Measure Ω} {Q : Measure X} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : Ω → ℝ} {g : X → ℝ} (hf : MemLp f 6 P) (hg : MemLp g 6 Q)
    (h₁ : (∫ x, f x ∂P) = 0) (h₃ : (∫ x, f x^3 ∂P) = 0) (h₅ : (∫ x, f x^5 ∂P) = 0) :
    (∫ x, (f x.1+g x.2)^6 ∂P.prod Q) =
      (∫ x, f x^6 ∂P) + (∫ x, g x^6 ∂Q) +
        15*(∫ x, f x^2 ∂P)*(∫ x, g x^4 ∂Q)+15*(∫ x, f x^4 ∂P)*(∫ x, g x^2 ∂Q) := by
  let T (j : ℕ) (x : Ω × X) := (f x.1)^j*(g x.2)^(6-j)*(Nat.choose 6 j:ℝ)
  have hsum (x : Ω × X) : (f x.1+g x.2)^6 = ∑ j ∈ Finset.range 7, T j x := add_pow (f x.1) (g x.2) 6
  have hI (j : ℕ) (hj : j ∈ Finset.range 7) : Integrable (T j) (P.prod Q) := by
    have hj' := Finset.mem_range.mp hj
    exact ((projected_power_integrable hf (by omega : j ≤ 6)).mul_prod
      (projected_power_integrable hg (Nat.sub_le _ _))).mul_const _
  have hT (j : ℕ) :
      (∫ x, T j x ∂P.prod Q) =
        (∫ x, f x^j ∂P)*(∫ x, g x^(6-j) ∂Q)*(Nat.choose 6 j:ℝ) := by
    unfold T
    rw [integral_mul_const]
    exact congrArg (fun t : ℝ => t*(Nat.choose 6 j:ℝ))
      (integral_prod_mul (fun x => f x^j) (fun x => g x^(6-j)))
  simp_rw [hsum]
  rw [integral_finsetSum _ hI]
  simp_rw [hT]
  norm_num [Finset.sum_range_succ,h₁,h₃,h₅,probReal_univ,
    show Nat.choose 6 2 = 15 by decide,show Nat.choose 6 4 = 15 by decide]; ring

theorem projected_copies_sixth_lp {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 6 P) (m : ℕ) :
    MemLp (fun x => ∑ i, f (x i)) 6 (copies P m) := by
  have hs (s : Finset (Fin m)) : MemLp (fun x => ∑ i ∈ s, f (x i)) 6 (copies P m) := by
    induction s using Finset.induction_on with
    | empty =>
        simp only [Finset.sum_empty]
        exact memLp_const 0
    | @insert i s hi ih =>
        simp only [Finset.sum_insert hi]
        exact (hf.comp_measurePreserving (measurePreserving_eval (fun _ : Fin m => P) i)).add ih
  exact hs Finset.univ

/-- Sixth moment of the sum of independent copies with vanishing odd moments. -/
theorem projected_copies_sixth {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (mf : Measurable f) (hf : MemLp f 6 P)
    (h₁ : (∫ x, f x ∂P) = 0) (h₃ : (∫ x, f x^3 ∂P) = 0) (h₅ : (∫ x, f x^5 ∂P) = 0) (m : ℕ) :
    (∫ y, (∑ i, f (y i))^6 ∂copies P m) =
      m*(∫ x, f x^6 ∂P)+15*m*(m-1:ℝ)*(∫ x, f x^2 ∂P)*(∫ x, f x^4 ∂P)+
        15*m*(m-1:ℝ)*(m-2:ℝ)*(∫ x, f x^2 ∂P)^3 := by
  induction m with
  | zero => simp
  | succ n ih =>
      have hp : MeasurePreserving (fun w : Fin (n+1) → Ω => (w 0,fun i : Fin n => w i.succ))
          (copies P (n+1)) (P.prod (copies P n)) :=
        measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0
      have hm : Measurable (fun p : Ω × (Fin n → Ω) => (f p.1+∑ i, f (p.2 i))^6) := by fun_prop
      have he := preserved_integral hp hm
      have hfour := projected_fourth_from_sixth hf
      simp only [Fin.sum_univ_succ]
      rw [← he,projected_product_sixth hf (projected_copies_sixth_lp hf n) h₁ h₃ h₅,ih,
        copies_fourth mf hfour h₁,copies_second mf hfour.second,h₁,Nat.cast_succ]
      ring

end
end V8.RealModel


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 380000

namespace V8.RealModel.TailBridge
noncomputable section

def projectedCenterFactor (b : TailBridge) (x : ℝ) := 1+b.d 1*b.tent x
def projectedCenterRatio (b : TailBridge) (x : ℝ) := b.k 1*x*b.tent x/b.projectedCenterFactor x

theorem Safe.projected_center_factor_lower {b : TailBridge} (hs : b.Safe 1) (x : ℝ) :
    1 ≤ b.projectedCenterFactor x := by
  have hd : 0 ≤ b.d 1 := by
    have h := hs.floor 1 (by norm_num) 0 (by simpa using b.tp.le)
    rw [b.weight_inside 1 (by simpa using b.tp.le)] at h
    simpa [tent] using h
  exact le_add_of_nonneg_right (mul_nonneg hd (b.tent_ge x))

theorem Safe.projected_center_ratio_bound {b : TailBridge} (hs : b.Safe 1) (x : ℝ) :
    |b.projectedCenterRatio x| ≤ b.projectedScoreCentralRadius := by
  unfold projectedCenterRatio
  rw [abs_div,abs_of_pos (zero_lt_one.trans_le (hs.projected_center_factor_lower x)),abs_mul,abs_mul,
    abs_of_nonneg b.k_nonneg,abs_of_nonneg (b.tent_ge x)]
  apply (div_le_self (mul_nonneg (mul_nonneg b.k_nonneg (abs_nonneg x)) (b.tent_ge x))
    (hs.projected_center_factor_lower x)).trans
  unfold projectedScoreCentralRadius
  rw [mul_assoc,mul_div_assoc]
  exact mul_le_mul_of_nonneg_left (b.tent_width x) b.k_nonneg

theorem Safe.projected_center_pdf_endpoints {b : TailBridge} (hs : b.Safe 1) {x : ℝ}
    (hx : |x| ≤ b.t) :
    b.pdf 1 x = b.c*phi x*b.projectedCenterFactor x*(1-b.projectedCenterRatio x) ∧
      b.pdf (-1) x = b.c*phi x*b.projectedCenterFactor x*(1+b.projectedCenterRatio x) := by
  have hA := (zero_lt_one.trans_le (hs.projected_center_factor_lower x)).ne'
  constructor
  · rw [pdf,rel,b.weight_inside 1 hx]
    unfold projectedCenterRatio
    field_simp [hA]
    unfold projectedCenterFactor
    ring
  · rw [pdf,rel,b.weight_inside (-1) hx,b.d_neg,b.k_neg]
    unfold projectedCenterRatio
    field_simp [hA]
    unfold projectedCenterFactor
    ring

theorem Safe.projected_geometric_density_center {b : TailBridge} (hs : b.Safe 1)
    {x : ℝ} (hx : |x| ≤ b.t) :
    b.projectedGeometricDensity x =
      b.c*phi x*b.projectedCenterFactor x*√(1-(b.projectedCenterRatio x)^2) := by
  obtain ⟨hP,hM⟩ := hs.projected_center_pdf_endpoints hx
  let A := b.c*phi x*b.projectedCenterFactor x
  let r := b.projectedCenterRatio x
  have hA : 0 ≤ A := mul_nonneg (mul_nonneg b.cp.le (phi_pos _).le)
    (zero_lt_one.trans_le (hs.projected_center_factor_lower x)).le
  rw [projectedGeometricDensity,hP,hM]
  change √((A*(1-r))*(A*(1+r))) = A*√(1-r^2)
  rw [show (A*(1-r))*(A*(1+r)) = A^2*(1-r^2) by ring,sqrt_mul (sq_nonneg _),sqrt_sq hA]

theorem Safe.projected_log_ratio_center_exact {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) {x : ℝ} (hx : |x| ≤ b.t) :
    b.projectedLogRatio x = -artanh (b.projectedCenterRatio x) := by
  obtain ⟨hP,hM⟩ := hs.projected_center_pdf_endpoints hx
  let A := b.c*phi x*b.projectedCenterFactor x
  let r := b.projectedCenterRatio x
  have hA : 0 < A := mul_pos (mul_pos b.cp (phi_pos _))
    (zero_lt_one.trans_le (hs.projected_center_factor_lower x))
  have hr := (hs.projected_center_ratio_bound x).trans_lt hz
  have hI := abs_lt.mp hr
  have hplus : 0 < 1+r := by linarith only [hI.1]
  have hminus : 0 < 1-r := by linarith only [hI.2]
  rw [projectedLogRatio,hP,hM,artanh_eq_half_log ⟨hI.1.le,hI.2.le⟩]
  change log (A*(1-r)/(A*(1+r)))/2 = -(1/2*log ((1+r)/(1-r)))
  rw [mul_div_mul_left _ _ hA.ne',log_div hminus.ne' hplus.ne',log_div hplus.ne' hminus.ne']
  ring

theorem projected_geometric_density_tail (b : TailBridge) {x : ℝ} (hx : b.t ≤ x) :
    b.projectedGeometricDensity x = b.c*phi x := by
  rw [projectedGeometricDensity,pdf,pdf,rel,rel,b.weight_right 1 hx,b.weight_right (-1) hx]
  have he : (b.c*exp (1*b.excess x)*phi x)*(b.c*exp ((-1)*b.excess x)*phi x) =
      (b.c*phi x)^2*(exp (b.excess x)*exp (-b.excess x)) := by simp only [one_mul,neg_one_mul]; ring
  rw [he,← exp_add,add_neg_cancel,exp_zero,mul_one,sqrt_sq (mul_nonneg b.cp.le (phi_pos x).le)]

theorem Safe.projected_artanh_center_bound {b : TailBridge} (hs : b.Safe 1)
    (hz : b.projectedScoreCentralRadius < 1) {x : ℝ} (hx : |x| ≤ b.t) :
    |b.projectedLogRatio x| ≤ |b.projectedCenterRatio x|/(1-b.projectedScoreCentralRadius^2) := by
  let r := b.projectedCenterRatio x
  let z := b.projectedScoreCentralRadius
  have hr := hs.projected_center_ratio_bound x
  have hr' := hr.trans_lt hz
  have hp : 0 < 1-|r|^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one |r|).mpr (by rwa [abs_abs]))
  have hz' : 0 < 1-z^2 := sub_pos.mpr ((sq_lt_one_iff_abs_lt_one z).mpr
    (by rwa [abs_of_nonneg ((abs_nonneg _).trans hr)]))
  rw [hs.projected_log_ratio_center_exact hz hx,abs_neg]
  calc
    _ = |artanh r-r+r| := by rw [sub_add_cancel]
    _ ≤ |artanh r-r|+|r| := abs_add_le _ _
    _ ≤ |r|^3/(1-|r|^2)+|r| := add_le_add (projected_artanh_error le_rfl hr') le_rfl
    _ = |r|/(1-|r|^2) := by field_simp [hp.ne']; ring
    _ ≤ _ := div_le_div_of_nonneg_left (abs_nonneg _) hz'
      (sub_le_sub_left (pow_le_pow_left₀ (abs_nonneg _) hr 2) _)

end
end V8.RealModel.TailBridge

