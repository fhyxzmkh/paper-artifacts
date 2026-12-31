import V8Math.OUProduct

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 210000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] (u : I → HeatDatum)

structure AxisTest (i : I) (t : ℝ) (F D : (I → ℝ) → ℝ) : Prop where
  mf : Measurable F
  md : Measurable D
  bf : UniformBound F
  bd : UniformBound D
  deriv : ∀ x s, HasDerivAt (fun r : ℝ => F (x+r • unitRow i))
      (Real.cos t * D (x+s • unitRow i)) s

theorem ouFlux_meas (i : I) (t : ℝ) : Measurable (ouFlux u i t) :=
  by
    have hm := (ouFlux_cont u i).measurable.comp (show Measurable (fun x : I → ℝ => (t,x)) by fun_prop)
    simp only [Function.comp_def,Function.uncurry_apply_pair] at hm
    exact hm

theorem ouFlux_bdd (i : I) (t : ℝ) : UniformBound (ouFlux u i t) :=
  (ouFlux_bound u i).comp (fun x => (t,x))

theorem ouValue_meas (t : ℝ) : Measurable (ouValue u t) :=
  by
    have hm := (ouValue_cont u).measurable.comp (show Measurable (fun x : I → ℝ => (t,x)) by fun_prop)
    simp only [Function.comp_def,Function.uncurry_apply_pair] at hm
    exact hm

theorem ouValue_bdd (t : ℝ) : UniformBound (ouValue u t) :=
  (ouValue_bound u).comp (fun x => (t,x))

theorem ouScore_meas (t : ℝ) (i : I) : Measurable (fun x => ouScore u t x i) :=
  by
    have hm := (ouScore_cont u i).measurable.comp (show Measurable (fun x : I → ℝ => (t,x)) by fun_prop)
    simp only [Function.comp_def] at hm
    exact hm

theorem ouScore_bdd (t : ℝ) (i : I) : UniformBound (fun x => ouScore u t x i) :=
  (ouScore_bound u i).comp (fun x => (t,x))

variable {i : I} {t : ℝ} {F D : (I → ℝ) → ℝ}

theorem AxisTest.balance (h : AxisTest i t F D) :
    (∫ x, frameBalance unitRow u i (t,x)*F x ∂gaussianRows I) =
      -Real.cos t*(∫ x, ouFlux u i t x*D x ∂gaussianRows I) := by
  let a := fun x => frameSlope unitRow u i (t,x)
  let b := ouFlux u i t
  have ma : Measurable a :=
    (frameSlope_cont unitRow u i).measurable.comp (show Measurable (fun x : I → ℝ => (t,x)) by fun_prop)
  have ba : UniformBound a := (frameSlope_bound unitRow u i).comp (fun x => (t,x))
  have mb : Measurable b := ouFlux_meas u i t
  have bb : UniformBound b := ouFlux_bdd u i t
  have hi : Integrable (fun x => a x * F x) (gaussianRows I) :=
    h.bf.mul_integrable h.mf (ba.integrable ma)
  have hj : Integrable (fun x => b x * D x) (gaussianRows I) :=
    h.bd.mul_integrable h.md (bb.integrable mb)
  have hx : Integrable (fun x => axisArg unitRow i x*(b x*F x)) (gaussianRows I) :=
    (bb.mul h.bf).mul_integrable (mb.mul h.mf) (axisArg_int _ _)
  have hg : Integrable (fun x => a x*F x+Real.cos t*(b x*D x)) (gaussianRows I) :=
    hi.add (hj.const_mul _)
  have hb : Integrable (fun x => b x*F x) (gaussianRows I) :=
    (bb.mul h.bf).integrable (mb.mul h.mf)
  have he := gaussianRows_stein (readColumn unitRow i) hb hg hx (by
    intro x s
    have hd := h.deriv x s
    rw [← identity_column i] at hd
    have hh := (frameFlux_direction unitRow u i x s t).mul hd
    convert hh using 1
    · rfl
    · dsimp only [a,b,ouFlux]
      ring)
  rw [integral_add hi (hj.const_mul _),integral_const_mul] at he
  have heq (x) : frameBalance unitRow u i (t,x)*F x =
      a x*F x-axisArg unitRow i x*(b x*F x) := by
    unfold a b ouFlux frameBalance
    ring
  simp_rw [heq]
  rw [integral_sub hi hx]
  change (∫ x, axisArg unitRow i x*(b x*F x) ∂gaussianRows I) = _ at he
  rw [he]
  unfold b
  ring

theorem ouSpeed_weak {G : (I → ℝ) → I → ℝ} (h : ∀ i, AxisTest i t F (fun x => G x i)) :
    (∫ x, ouSpeed u t x*F x ∂gaussianRows I) =
      -(Real.sin t*Real.cos t) * ∫ x, ouValue u t x * rowRead (ouScore u t x) (G x)
        ∂gaussianRows I := by
  have hi (i : I) (_ : i ∈ Finset.univ) :=
    (h i).bf.mul_integrable (h i).mf (frameBalance_integral unitRow u i t).1
  have hj (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun x => ouFlux u i t x * G x i) (gaussianRows I) :=
    (h i).bd.mul_integrable (h i).md ((ouFlux_bdd u i t).integrable (ouFlux_meas u i t))
  simp_rw [ouSpeed_sum u t, mul_assoc (Real.sin t),Finset.sum_mul]
  rw [integral_const_mul,integral_finsetSum _ hi]
  simp_rw [fun i => (h i).balance u]
  rw [← Finset.mul_sum,← integral_finsetSum _ hj]
  simp only [ouFlux,frameFlux,ouValue,ouScore,rowRead,Finset.mul_sum,mul_assoc,neg_mul,mul_neg]

end
end V8.RealModel
