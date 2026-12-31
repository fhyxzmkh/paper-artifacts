import V8Math.ProjectedExchangeWeightedMoments
import V8Math.ProjectedSizeBias

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel
noncomputable section

/-- The curvature constant during each exchange of two projection weights in F.1. -/
theorem projected_exchange_curvature_lower {I : Type} [Fintype I] {P : Measure ℝ}
    [IsProbabilityMeasure P] {s : ℝ → ℝ} (hs : CenterTerm P s) (h4 : FourthLp s P)
    {θ ψ y Y Il Iu I3 I4 : ℝ} (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (hY : -Y ≤ ψ-θ*y)
    (hy : |y| ≤ Y) (hIl : 0 < Il) (hl : Il ≤ ∫ u, s u^2 ∂P)
    (hu : (∫ u, s u^2 ∂P) ≤ Iu) (h3 : |∫ u, s u^3 ∂P| ≤ I3)
    (h4u : (∫ u, s u^4 ∂P) ≤ I4)
    (m : ℕ) (p : I → ℝ) (hp : ∀ k, p k ∈ Icc (0:ℝ) 1) (hm : (∑ k, p k) = (m:ℝ))
    {i j : I} (hij : i ≠ j) :
    let Z := Y+I3/Il+3/2*((m:ℝ)*Iu+(I4+2*Y*I3)/Il+Y^2)
    4*(Il*exp (-Z)) ≤ ∫ x, projectedCurvature θ ψ ((∑ k, p k*s (x k))+y)*
      (s (x i)-s (x j))^2 ∂repetitions I P := by
  classical
  dsimp only
  let V := ∫ u, s u^2 ∂P
  let V₃ := ∫ u, s u^3 ∂P
  let V₄ := ∫ u, s u^4 ∂P
  let μ := repetitions I P
  let D (x : I → ℝ) := s (x i)-s (x j)
  let L (x : I → ℝ) := ∑ k, p k*s (x k)
  let E := ∑ k : {k : I // ¬(k=i ∨ k=j)}, p k.1^2
  let J := p i^2+p j^2
  let Q := (m:ℝ)*Iu+(I4+2*Y*I3)/Il+Y^2
  let Z := Y+I3/Il+3/2*Q
  have hV : 0 < V := hIl.trans_le hl
  have hI3 : 0 ≤ I3 := (abs_nonneg V₃).trans h3
  have hV₄ : 0 ≤ V₄ := by
    apply integral_nonneg
    intro u
    positivity
  have hI4 : 0 ≤ I4 := hV₄.trans h4u
  have hY0 : 0 ≤ Y := (abs_nonneg _).trans hy
  have hmD : Measurable D :=
    (hs.meas.comp (measurable_pi_apply i)).sub (hs.meas.comp (measurable_pi_apply j))
  have hmL : Measurable L := Finset.measurable_sum _ fun k _ =>
    (hs.meas.comp (measurable_pi_apply k)).const_mul _
  obtain ⟨hW,hLW,hL₂W,hIW,hIL₂W⟩ := projected_exchange_weighted_moments hs h4 p hij
  have hmass : 0 < ∫ x, D x^2 ∂μ := by
    change 0 < ∫ x, (s (x i)-s (x j))^2 ∂μ
    rw [hW]
    exact mul_pos (by norm_num) hV
  have hsum : J+E ≤ (m:ℝ) := by
    have hSE : (∑ k, p k^2) = J+E := by
      simpa only [← pow_two,J,E] using projected_weighted_pair_sum p p hij
    rw [← hSE,← hm]
    exact Finset.sum_le_sum fun k _ => by
      nlinarith only [mul_nonneg (hp k).1 (sub_nonneg.mpr (hp k).2)]
  have hJ : 0 ≤ J := add_nonneg (sq_nonneg _) (sq_nonneg _)
  have hJ2 : J ≤ 2 := by
    unfold J
    nlinarith only [mul_nonneg (hp i).1 (sub_nonneg.mpr (hp i).2),
      mul_nonneg (hp j).1 (sub_nonneg.mpr (hp j).2),(hp i).2,(hp j).2]
  have hmean : |∫ x, L x*D x^2 ∂μ| ≤ 2*I3 := by
    rw [hLW,abs_mul,abs_of_nonneg (add_nonneg (hp i).1 (hp j).1)]
    exact mul_le_mul (by linarith only [(hp i).2,(hp j).2]) h3 (abs_nonneg _) (by norm_num)
  have hboundII : 2*I3 ≤ (I3/Il)*(2*V) := by
    have h := mul_le_mul_of_nonneg_left hl (div_nonneg hI3 hIl.le)
    have he : I3/Il*Il = I3 := div_mul_cancel₀ _ hIl.ne'
    linarith only [h,he]
  have hmean' : |∫ x, L x*D x^2 ∂μ| ≤ (I3/Il)*(∫ x, D x^2 ∂μ) := by
    rw [hW]
    exact hmean.trans hboundII
  have hquad : (∫ x, L x^2*D x^2 ∂μ) ≤ (2*V)*((m:ℝ)*Iu+I4/Il) := by
    rw [hL₂W]
    have h₁ : J*V₄ ≤ 2*I4 := mul_le_mul hJ2 h4u hV₄ (by norm_num)
    have h₂ := mul_le_mul_of_nonneg_right hsum (sq_nonneg V)
    have h₃ := mul_le_mul_of_nonneg_left hu (mul_nonneg (Nat.cast_nonneg m) hV.le)
    have h₄ := mul_le_mul_of_nonneg_right hl (div_nonneg hI4 hIl.le)
    have he : Il*(I4/Il) = I4 := by field_simp [hIl.ne']
    have hnon : 0 ≤ p i*p j*V^2 := mul_nonneg (mul_nonneg (hp i).1 (hp j).1) (sq_nonneg _)
    change J*(V₄+V^2)-4*p i*p j*V^2+2*E*V^2 ≤ _
    nlinarith only [h₁,h₂,h₃,h₄,he,hnon,mul_nonneg hJ (sq_nonneg V)]
  have hILW : Integrable (fun x => L x*D x^2) μ := by
    have he : Integrable (fun x => L x^2*D x^2+D x^2) μ := hIL₂W.add hIW
    refine he.mono' (hmL.mul (hmD.pow_const 2)).aestronglyMeasurable (ae_of_all _ fun u => ?_)
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (sq_nonneg (D u)),← add_one_mul]
    refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
    nlinarith only [sq_nonneg (|L u|-1/2),sq_abs (L u)]
  have hshift : (∫ x, (L x+y)^2*D x^2 ∂μ) =
      (∫ x, L x^2*D x^2 ∂μ)+2*y*(∫ x, L x*D x^2 ∂μ)+y^2*(∫ x, D x^2 ∂μ) := by
    have hh (x : I → ℝ) : (L x+y)^2*D x^2 = L x^2*D x^2 + (2*y)*(L x*D x^2)+y^2*D x^2 := by
      ring
    have hsum : Integrable (fun x => L x^2*D x^2+(2*y)*(L x*D x^2)) μ :=
      hIL₂W.add (hILW.const_mul (2*y))
    simp_rw [hh]
    rw [integral_add hsum (hIW.const_mul _),integral_add hIL₂W (hILW.const_mul _),integral_const_mul,
      integral_const_mul]
  have hquad' : (∫ x, (L x+y)^2*D x^2 ∂μ) ≤ Q*(∫ x, D x^2 ∂μ) := by
    rw [hshift,hW]
    have hcross : 2*y*(∫ x, L x*D x^2 ∂μ) ≤ 2*Y*((I3/Il)*(2*V)) := calc
      _ ≤ |2*y*(∫ x, L x*D x^2 ∂μ)| := le_abs_self _
      _ = (2*|y|)*|∫ x, L x*D x^2 ∂μ| := by rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
      _ ≤ _ := mul_le_mul (mul_le_mul_of_nonneg_left hy (by norm_num))
        (hmean.trans hboundII) (abs_nonneg _) (by positivity)
    have hy₂ := pow_le_pow_left₀ (abs_nonneg y) hy 2
    rw [sq_abs] at hy₂
    have h₂V : 0 ≤ 2*V := mul_nonneg (by norm_num) hV.le
    have hconst := mul_le_mul_of_nonneg_right hy₂ h₂V
    change (∫ x, L x^2*D x^2 ∂μ)+2*y*(∫ x, L x*D x^2 ∂μ)+y^2*(2*V) ≤ Q*(2*V)
    calc
      _ ≤ (2*V)*((m:ℝ)*Iu+I4/Il)+2*Y*((I3/Il)*(2*V))+Y^2*(2*V) :=
        add_le_add (add_le_add hquad hcross) hconst
      _ = _ := by unfold Q; rw [add_div]; ring
  have hJensen := projected_size_bias_curvature_lower hθ hψ hY hmD hmL hIW hmass hIL₂W hmean' hquad'
  rw [hW] at hJensen
  change 4*(Il*exp (-Z)) ≤ _
  have bound (x : ℝ) : 2*exp (-Z)*(2*x) = 4*(x*exp (-Z)) := by ring
  have hZ : -Y-I3/Il-3/2*Q = -Z := by unfold Z; ring
  rw [hZ,bound] at hJensen
  exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hl (exp_pos _).le) (by norm_num)).trans hJensen

end
end V8.RealModel