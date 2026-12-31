import V8Math.ProjectedShift
import Mathlib.MeasureTheory.Integral.Prod

open Real MeasureTheory Set
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel
noncomputable section

private theorem projected_expected_deriv_of_interval {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {f g : ℝ → Ω → ℝ}
    (fi : ∀ t, Integrable (f t) P)
    (gc : Continuous (fun t => ∫ x, g t x ∂P))
    (gx : ∀ x, Continuous (fun t => g t x))
    (hd : ∀ t x, HasDerivAt (fun u => f u x) (g t x) t)
    (a : ℝ)
    (hj : ∀ b, Integrable (Function.uncurry g) ((volume.restrict (uIoc a b)).prod P)) :
    HasDerivAt (fun t => ∫ x, f t x ∂P) (∫ x, g a x ∂P) a := by
  have he (b : ℝ) :
      (∫ x, f b x ∂P) = (∫ t in a..b, ∫ x, g t x ∂P)+(∫ x, f a x ∂P) := calc
    _ = ((∫ x, f b x ∂P)-(∫ x, f a x ∂P))+(∫ x, f a x ∂P) := by ring
    _ = (∫ x, f b x-f a x ∂P)+(∫ x, f a x ∂P) := by
      rw [integral_sub (fi b) (fi a)]
    _ = (∫ x, (∫ t in a..b, g t x) ∂P)+(∫ x, f a x ∂P) := by
      refine congrArg (fun q : ℝ => q+(∫ x, f a x ∂P)) (integral_congr_ae (ae_of_all _ fun x => ?_))
      exact (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hd t x)
        ((gx x).intervalIntegrable a b)).symm
    _ = _ := by rw [intervalIntegral_integral_swap (hj b)]
  have hd' : HasDerivAt (fun b => ∫ t in a..b, ∫ x, g t x ∂P) (∫ x, g a x ∂P) a :=
    intervalIntegral.integral_hasDerivAt_right (gc.intervalIntegrable a a)
      gc.stronglyMeasurable.stronglyMeasurableAtFilter gc.continuousAt
  rw [funext he]
  exact hd'.add_const (∫ x, f a x ∂P)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {θ ψ : ℝ} {X D : Ω → ℝ}

private theorem projected_uIoc_abs {a b t : ℝ} (ht : t ∈ uIoc a b) : |t| ≤ |a|+|b| := by
  have hmin : -(|a|+|b|) ≤ min a b :=
    le_min (by linarith only [neg_abs_le a,abs_nonneg b])
      (by linarith only [neg_abs_le b,abs_nonneg a])
  have hmax : max a b ≤ |a|+|b| :=
    max_le (by linarith only [le_abs_self a,abs_nonneg b])
      (by linarith only [le_abs_self b,abs_nonneg a])
  exact abs_le.mpr ⟨hmin.trans ht.1.le,ht.2.trans hmax⟩

/-- Exact first and second differentiation of the expected kernel along a diagonal exchange. -/
theorem projected_exchange_derivatives (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    (mX : Measurable X) (mD : Measurable D)
    (hX : MemLp X 2 P) (hD : MemLp D 2 P) (a : ℝ) :
    HasDerivAt (fun t => ∫ u, projectedKernel θ ψ (X u+t*D u) ∂P)
      (∫ u, projectedKernelSlope θ ψ (X u+a*D u)*D u ∂P) a ∧
    HasDerivAt (fun t => ∫ u, projectedKernelSlope θ ψ (X u+t*D u)*D u ∂P)
      (∫ u, projectedCurvature θ ψ (X u+a*D u)*(D u)^2 ∂P) a := by
  let V (t : ℝ) (u : Ω) := X u+t*D u
  let f (t : ℝ) (u : Ω) := projectedKernel θ ψ (V t u)
  let g (t : ℝ) (u : Ω) := projectedKernelSlope θ ψ (V t u)*D u
  let k (t : ℝ) (u : Ω) := projectedCurvature θ ψ (V t u)*(D u)^2
  have hSlope : Continuous (projectedKernelSlope θ ψ) :=
    continuous_iff_continuousAt.mpr fun t => (projected_kernel_slope_deriv θ ψ t).continuousAt
  have hCurv : Continuous (projectedCurvature θ ψ) :=
    continuous_iff_continuousAt.mpr fun t => (projected_curvature_deriv θ ψ t).continuousAt
  have hv (t : ℝ) : MemLp (V t) 2 P := hX.add (hD.const_mul t)
  have fi (t : ℝ) : Integrable (f t) P := projected_kernel_integrable hθ hψ (hv t)
  have gi (t : ℝ) : Integrable (g t) P :=
    (projected_kernel_slope_lp hθ hψ (hv t)).integrable_mul hD
  have mV : Measurable (Function.uncurry V) :=
    (mX.comp measurable_snd).add (measurable_fst.mul (mD.comp measurable_snd))
  have gm : Measurable (Function.uncurry g) :=
    (hSlope.measurable.comp mV).mul (mD.comp measurable_snd)
  have km : Measurable (Function.uncurry k) :=
    (hCurv.measurable.comp mV).mul ((mD.comp measurable_snd).pow_const (2:ℕ))
  have hVx (x : Ω) : Continuous (fun t => V t x) := by
    change Continuous (fun t : ℝ => X x+t*D x)
    exact continuous_const.add (continuous_id.mul continuous_const)
  have gx (x : Ω) : Continuous (fun t => g t x) := (hSlope.comp (hVx x)).mul continuous_const
  have kx (x : Ω) : Continuous (fun t => k t x) := (hCurv.comp (hVx x)).mul continuous_const
  have fv (t : ℝ) (x : Ω) : HasDerivAt (fun u => V u x) (D x) t := by
    simpa only [V,id,one_mul] using ((hasDerivAt_id t).mul_const (D x)).const_add (X x)
  have fd (t : ℝ) (x : Ω) : HasDerivAt (fun u => f u x) (g t x) t := by
    simpa only [f,g,Function.comp_def] using (projected_kernel_deriv θ ψ (V t x)).comp t (fv t x)
  have gd (t : ℝ) (x : Ω) : HasDerivAt (fun u => g u x) (k t x) t := by
    have h := ((projected_kernel_slope_deriv θ ψ (V t x)).comp t (fv t x)).mul_const (D x)
    convert h using 1
    · rfl
    · unfold k
      ring
  let F (x : Ω) := (64/27)*(D x)^2
  have hFi : Integrable F P := hD.integrable_sq.const_mul _
  have hk (t : ℝ) (x : Ω) : ‖k t x‖ ≤ F x := by
    change ‖projectedCurvature θ ψ (V t x)*(D x)^2‖ ≤ F x
    rw [Real.norm_eq_abs,abs_mul,abs_of_pos (projected_curvature_pos θ ψ _),
      abs_of_nonneg (sq_nonneg (D x))]
    exact mul_le_mul_of_nonneg_right (projected_curvature_le hθ hψ _) (sq_nonneg _)
  have hkcont : Continuous (fun t => ∫ x, k t x ∂P) := by
    refine continuous_of_dominated (F := k) (bound := F) (fun t => ?_)
      (fun t => ae_of_all _ (hk t)) hFi (ae_of_all _ kx)
    have hm : Measurable (fun x : Ω => (t,x)) := measurable_const.prodMk measurable_id
    have hm' : Measurable ((Function.uncurry k) ∘ (fun x : Ω => (t,x))) := km.comp hm
    exact hm'.aestronglyMeasurable
  have hFinite (b t : ℝ) : IsFiniteMeasure (volume.restrict (uIoc b t)) := by
    rcases le_total b t with hh | hh
    · rw [uIoc_of_le hh]
      infer_instance
    · rw [uIoc_of_ge hh]
      infer_instance
  have hkJoint (b t : ℝ) : Integrable (Function.uncurry k)
      ((volume.restrict (uIoc b t)).prod P) := by
    let _ := hFinite b t
    exact (hFi.comp_snd (volume.restrict (uIoc b t))).mono' km.aestronglyMeasurable
      (ae_of_all _ fun u => hk u.1 u.2)
  have hgDeriv (b : ℝ) :
      HasDerivAt (fun t => ∫ x, g t x ∂P) (∫ x, k b x ∂P) b :=
    projected_expected_deriv_of_interval gi hkcont kx gd b (hkJoint b)
  have hgCont : Continuous (fun t => ∫ x, g t x ∂P) :=
    continuous_iff_continuousAt.mpr fun t => (hgDeriv t).continuousAt
  have hgJoint (b : ℝ) : Integrable (Function.uncurry g)
      ((volume.restrict (uIoc a b)).prod P) := by
    let A := |a|+|b|
    let F (x : Ω) := (64/27)*(A+1)*(X x^2+D x^2)
    have hF : Integrable F P := (hX.integrable_sq.add hD.integrable_sq).const_mul _
    let _ := hFinite a b
    have ht : ∀ᵐ u ∂(volume.restrict (uIoc a b)).prod P, u.1 ∈ uIoc a b :=
      (measurePreserving_fst (ν := P)).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_uIoc)
    refine (hF.comp_snd (volume.restrict (uIoc a b))).mono' gm.aestronglyMeasurable ?_
    filter_upwards [ht] with u hu
    have huA : |u.1| ≤ A := projected_uIoc_abs hu
    have hVb : |V u.1 u.2| ≤ |X u.2|+A*|D u.2| := by
      unfold V
      exact (abs_add_le _ _).trans
        (by rw [abs_mul]; exact add_le_add le_rfl (mul_le_mul_of_nonneg_right huA (abs_nonneg _)))
    have hL : |V u.1 u.2| * |D u.2| ≤ (A+1)*(X u.2^2+D u.2^2) := calc
      _ ≤ (|X u.2|+A*|D u.2|)*|D u.2| := mul_le_mul_of_nonneg_right hVb (abs_nonneg _)
      _ = |X u.2| * |D u.2|+A*(D u.2)^2 := by rw [add_mul,mul_assoc,← pow_two,sq_abs]
      _ ≤ _ := by
        have hA : 0 ≤ A := add_nonneg (abs_nonneg _) (abs_nonneg _)
        nlinarith only [sq_nonneg (|X u.2|-|D u.2|),sq_abs (X u.2),sq_abs (D u.2),
          mul_nonneg hA (sq_nonneg (X u.2)),sq_nonneg (X u.2),sq_nonneg (D u.2)]
    change ‖projectedKernelSlope θ ψ (V u.1 u.2)*D u.2‖ ≤ F u.2
    rw [Real.norm_eq_abs,abs_mul]
    have hh := mul_le_mul_of_nonneg_right (projected_kernel_slope_growth hθ hψ (V u.1 u.2))
      (abs_nonneg (D u.2))
    exact hh.trans (by simpa only [F,mul_assoc] using
      mul_le_mul_of_nonneg_left hL (by norm_num : (0:ℝ) ≤ 64/27))
  exact ⟨projected_expected_deriv_of_interval fi hgCont gx fd a hgJoint,hgDeriv a⟩

/-- Curvature 4c of the expected kernel offsets the second derivative of the squared weight penalty. -/
theorem projected_exchange_convex (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0)
    (mX : Measurable X) (mD : Measurable D)
    (hX : MemLp X 2 P) (hD : MemLp D 2 P) {S : Set ℝ} (hS : Convex ℝ S) (c r d : ℝ)
    (hl : ∀ t ∈ interior S,
      4*c ≤ ∫ u, projectedCurvature θ ψ (X u+t*D u)*(D u)^2 ∂P) :
    ConvexOn ℝ S (fun t => (∫ u, projectedKernel θ ψ (X u+t*D u) ∂P) -
      (2*c*t^2+r*t+d)) := by
  let H (t : ℝ) := (∫ u, projectedKernel θ ψ (X u+t*D u) ∂P) - (2*c*t^2+r*t+d)
  let H' (t : ℝ) := (∫ u, projectedKernelSlope θ ψ (X u+t*D u)*D u ∂P) - (4*c*t+r)
  have h₁ (t : ℝ) : HasDerivAt H (H' t) t := by
    have hq (j : ℝ) : HasDerivAt (fun z : ℝ => 2*c*z^2+r*z+d) (4*c*j+r) j := by
      have h := (((hasDerivAt_id j |>.pow 2).const_mul (2*c)).add
        ((hasDerivAt_id j).const_mul r)).add_const d
      convert h using 1
      · rfl
      · simp only [id, pow_one,Nat.reduceSub,Nat.cast_ofNat,mul_one]
        ring
    exact (projected_exchange_derivatives hθ hψ mX mD hX hD t).1.sub (hq t)
  have h₂ (t : ℝ) : HasDerivAt H'
      ((∫ u, projectedCurvature θ ψ (X u+t*D u)*(D u)^2 ∂P)-4*c) t := by
    have hq : HasDerivAt (fun z : ℝ => 4*c*z+r) (4*c) t := by
      simpa only [id,mul_one] using (((hasDerivAt_id t).const_mul (4*c)).add_const r)
    exact (projected_exchange_derivatives hθ hψ mX mD hX hD t).2.sub hq
  have he : deriv H = H' := funext fun t => (h₁ t).deriv
  have hc : Continuous H := continuous_iff_continuousAt.mpr fun t => (h₁ t).continuousAt
  refine convexOn_of_deriv2_nonneg hS hc.continuousOn
    (fun t _ => (h₁ t).differentiableAt.differentiableWithinAt) ?_ ?_
  · rw [he]
    exact fun t _ => (h₂ t).differentiableAt.differentiableWithinAt
  · intro t ht
    change 0 ≤ deriv (deriv H) t
    rw [he,(h₂ t).deriv]
    exact sub_nonneg.mpr (hl t ht)

end
end V8.RealModel

