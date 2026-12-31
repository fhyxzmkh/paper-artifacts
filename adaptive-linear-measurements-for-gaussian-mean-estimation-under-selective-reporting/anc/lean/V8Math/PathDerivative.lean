import V8Math.PathModel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] {q : ScorePath} {a : ℝ}
    {B : J → I → ℝ} {C : I → I → ℝ} {f : ℝ → (J → ℝ) → ℝ} {g : (J → ℝ) → ℝ}

theorem BoundedPath.test_bound (hf : BoundedPath a f g) : UniformBound (f a) := by
  obtain ⟨M,hM⟩ := hf.env
  exact ⟨M,(hM (fun _ => 0)).nonneg,fun x => (hM x).1 a (mem_of_mem_nhds (path_mem a))⟩

theorem BoundedPath.observe (hf : BoundedPath a f g) (B : J → I → ℝ) :
    BoundedPath a (fun b x => f b (observeRows B x)) (fun x => g (observeRows B x)) := by
  obtain ⟨M,hM⟩ := hf.env
  exact ⟨fun b => (hf.meas b).comp (observeRows_meas B),hf.slope.comp (observeRows_meas B),
    fun x => hf.deriv _,M,fun x => hM _⟩

theorem ScorePath.Regular.derivative (h : q.Regular) (ha : a ∈ pathInterval)
    (hc : Represents B C) (hf : BoundedPath a f g) (hg : UniformBound g) :
    HasDerivWithinAt (q.test B f)
      ((∫ x, g (observeRows B x) ∂repetitions I (q.law a))+
       ∫ x, f a (observeRows B x)*q.representative C a x ∂repetitions I (q.law a))
      pathInterval a := by
  let _ := h.prob a ha
  have hs := h.center_score a ha
  have ht := path_derivative_on h.prob h.density ha hs.meas (h.motion a ha) (hf.observe B)
  have hi : Integrable (fun x => g (observeRows B x)) (repetitions I (q.law a)) :=
    (hg.comp _).integrable (hf.slope.comp (observeRows_meas B))
  have hj : Integrable (fun x => f a (observeRows B x)*pathTotal (q.score a) x)
      (repetitions I (q.law a)) :=
    ((hf.test_bound.comp _).two ((hf.meas _).comp (observeRows_meas B))).integrable_mul
      (pathTotal_lp I hs)
  rw [integral_add hi hj,h.redirect ha hc (hf.meas _) hf.test_bound] at ht
  exact ht

theorem ScorePath.Regular.record_score (h : q.Regular) (ha : a ∈ pathInterval)
    (hc : Represents B C) (mg : Measurable g) (hg : UniformBound g) :
    HasDerivWithinAt (fun b => ∫ x, g (observeRows B x) ∂repetitions I (q.law b))
      (∫ x, g (observeRows B x)*q.representative C a x ∂repetitions I (q.law a))
      pathInterval a := by
  have hh : UniformBound (fun _ : J → ℝ => (0:ℝ)) := ⟨0,le_rfl,fun _ => by simp⟩
  simpa only [integral_zero,zero_add] using!
    h.derivative ha hc (bounded_constant a mg hg) hh

end
end V8.RealModel
