import V8Math.PriorInequality

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {e S : Ω → ℝ}

theorem score_square_mean (hs : MemLp S 2 P) (hz : (∫ x, S x ∂P) = 0) (a b : ℝ) :
    MemLp (fun x => a*S x+b) 2 P ∧
    (∫ x, (a*S x+b)^2 ∂P) = a^2*(∫ x, S x^2 ∂P) + b^2 := by
  have hi := hs.integrable (by norm_num)
  have hh : Integrable (fun x => a^2*S x^2+2*a*b*S x) P :=
    (hs.integrable_sq.const_mul _).add (hi.const_mul _)
  refine ⟨(hs.const_mul a).add (memLp_const _),?_⟩
  simp_rw [show ∀ x, (a*S x+b)^2 = a^2*S x^2+2*a*b*S x+b^2 by intro x;ring]
  rw [integral_add hh (integrable_const _),integral_add (hs.integrable_sq.const_mul _)
    (hi.const_mul _),integral_const_mul,integral_const_mul,hz,
    integral_const,probReal_univ,one_smul]
  ring

theorem score_pair_mean (he : MemLp e 2 P) (hs : MemLp S 2 P) (a b : ℝ) :
    (∫ x, e x*(a*S x+b) ∂P) =
    a*(∫ x, e x*S x ∂P) + b*(∫ x, e x ∂P) := by
  simp_rw [show ∀ x, e x*(a*S x+b) = a*(e x*S x)+b*e x by intro x;ring]
  have hi : Integrable (fun x => e x*S x) P := he.integrable_mul hs
  rw [integral_add (hi.const_mul _)
    ((he.integrable (by norm_num)).const_mul _),integral_const_mul,integral_const_mul]

omit [IsProbabilityMeasure P] in
theorem score_quadratic (he : MemLp e 2 P) (hs : MemLp S 2 P) (c : ℝ) :
    2*c*(∫ x, e x*S x ∂P) ≤ c^2*(∫ x, e x^2 ∂P)+(∫ x, S x^2 ∂P) := by
  have hi : Integrable (fun x => 2*c*(e x*S x)) P := (he.integrable_mul hs).const_mul _
  have hj : Integrable (fun x => c^2*e x^2+S x^2) P :=
    (he.integrable_sq.const_mul _).add hs.integrable_sq
  have h := integral_mono hi hj (fun x => by dsimp;linarith [sq_nonneg (c*e x-S x)])
  rw [integral_const_mul,integral_add (he.integrable_sq.const_mul _) hs.integrable_sq,
    integral_const_mul] at h
  exact h

theorem prior_score_bound (he : MemLp e 2 P) (hs : MemLp S 2 P)
    (hz : (∫ x, S x ∂P) = 0) {w t : ℝ} {m m' : ℝ → ℝ}
    (hm : m t = ∫ x, e x ∂P) (hd : m' t = (∫ x, e x*S x ∂P)-w) (c : ℝ) :
    2*c*(w*priorDensity t+priorSlope m m' t) ≤
    c^2*(priorDensity t*(∫ x, e x^2 ∂P)) + priorDensity t*(∫ x, S x^2 ∂P) + priorFlux t^2 := by
  obtain ⟨hi,hb⟩ := score_square_mean hs hz (priorRoot t) (priorFlux t)
  have h := score_quadratic he hi (c*priorRoot t)
  rw [hb,score_pair_mean he hs] at h
  rw [priorSlope,hm,hd,priorDensity]
  linarith

end
end V8.RealModel
