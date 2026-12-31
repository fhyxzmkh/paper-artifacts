import V8Math.OUProjected

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 250000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} (B : Fin n → I → ℝ) (u : I → HeatDatum)

theorem ouRate_control :
    ∃ b : (I → ℝ) → ℝ, Integrable b (gaussianRows I) ∧ ∀ᵐ x ∂gaussianRows I,
      ∀ t : ℝ, |ouRate B u t x| ≤ b x ∧
        HasDerivAt (fun a => ouDensity B u a x) (ouRate B u t x) t := by
  obtain ⟨c,hc,hd⟩ := ouSpeed_control u
  have hb : AdaptiveRows (fun _ : I → ℝ => B) := ⟨measurable_const,fun _ _ _ _ => rfl⟩
  have hi : Integrable (fun p : (I → ℝ) × (I → ℝ) => c (redraw B p.1 p.2))
      ((gaussianRows I).prod (gaussianRows I)) :=
    by
      have hj := (adaptive_refresh hb).integrable_comp_of_integrable hc
      simp only [Function.comp_def,refreshPath] at hj
      exact hj
  refine ⟨spanAverage B c,hi.integral_prod_left,?_⟩
  filter_upwards [hi.prod_right_ae] with x hx
  have hF : ParamControl (gaussianRows I) (fun t y => ouValue u t (redraw B x y)) :=
    by
      apply ParamControl.of_bound
      have hh := (ouValue_bound u).comp (fun p : ℝ × (I → ℝ) => (p.1,redraw B x p.2))
      simp only [Function.uncurry_apply_pair] at hh
      exact hh
  have hG : ParamControl (gaussianRows I) (fun t y => ouSpeed u t (redraw B x y)) :=
    ⟨_,hx,fun t y => hd t (redraw B x y)⟩
  have mF (t : ℝ) : Measurable (fun y => ouValue u t (redraw B x y)) :=
    (ouValue_meas u t).comp (redraw_fixed_meas B x)
  have mG (t : ℝ) : Measurable (fun y => ouSpeed u t (redraw B x y)) :=
    (ouSpeed_meas u t).comp (redraw_fixed_meas B x)
  intro t
  exact ⟨(norm_integral_le_integral_norm (μ := gaussianRows I)
      (fun y => ouSpeed u t (redraw B x y))).trans
      (integral_mono (hG.integrable t (mG t)).norm hx (fun y => hd t (redraw B x y))),
    controlled_deriv hF hG mF mG (fun a y => ouSpeed_time u a (redraw B x y)) t⟩

theorem entropy_mul_deriv {f : ℝ → ℝ} {d t : ℝ} (h : HasDerivAt f d t) (hp : 0 < f t) :
    HasDerivAt (fun x => f x * Real.log (f x)) (d*(Real.log (f t)+1)) t := by
  have he := h.mul (h.log hp.ne')
  rw [mul_div_cancel₀ _ hp.ne'] at he
  rw [mul_add,mul_one]
  exact he

theorem ouEntropy_deriv (t : ℝ) : HasDerivAt (ouEntropy B u)
    (∫ x, ouSpeed u t x * Real.log (ouDensity B u t x) ∂gaussianRows I) t := by
  let F := fun t x => ouDensity B u t x * Real.log (ouDensity B u t x)
  let G := fun t x => ouRate B u t x * (Real.log (ouDensity B u t x)+1)
  have mF (a : ℝ) : Measurable (F a) :=
    (ouDensity_meas B u a).mul (ouDensity_meas B u a).log
  have mG (a : ℝ) : Measurable (G a) :=
    (ouRate_meas B u a).mul ((ouDensity_meas B u a).log.add_const _)
  have bF : UniformBound (F t) :=
    ((ouDensity_bound B u).mul (ouLog_bound B u)).comp (fun x => (t,x))
  obtain ⟨M,hM,hm⟩ := (ouLog_bound B u).add (UniformBound.const 1)
  obtain ⟨b,hi,he⟩ := ouRate_control B u
  have hh : HasDerivAt (fun a => ∫ x, F a x ∂gaussianRows I)
      (∫ x, G t x ∂gaussianRows I) t := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := G)
      (s := Set.univ) univ_mem (Eventually.of_forall fun a => (mF a).aestronglyMeasurable)
      (bF.integrable (mF _)) (mG t).aestronglyMeasurable ?_ (hi.mul_const M) ?_).2
    · filter_upwards [he] with x hx a _
      unfold G
      rw [Real.norm_eq_abs,abs_mul]
      exact mul_le_mul (hx a).1 (hm (a,x)) (abs_nonneg _) ((abs_nonneg _).trans (hx a).1)
    · filter_upwards [he] with x hx a _
      exact entropy_mul_deriv (hx a).2 (ouDensity_pos B u a x)
  have hj := ((ouLog_bound B u).comp (fun x => (t,x))).mul_integrable
    (ouDensity_meas B u t).log (ouRate_int B u t)
  have hn : (∫ x, G t x ∂gaussianRows I) =
      (∫ x, ouSpeed u t x * Real.log (ouDensity B u t x) ∂gaussianRows I) := by
    simp only [G,mul_add,mul_one]
    rw [integral_add (f := fun x => ouRate B u t x * Real.log (ouDensity B u t x))
      hj (ouRate_int _ _ _),ouRate_zero,add_zero,ouRate_test]
  rw [hn] at hh
  exact hh

end
end V8.RealModel
