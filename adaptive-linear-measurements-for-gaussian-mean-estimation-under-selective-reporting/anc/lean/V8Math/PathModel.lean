import V8Math.PathProxy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pathInterval : Set ℝ := Icc (-1:ℝ) 1

structure ScorePath where
  law : ℝ → Measure ℝ
  pdf : ℝ → ℝ → ℝ
  score : ℝ → ℝ → ℝ
  spatial : ℝ → ℝ → ℝ
  speed : ℝ → ℝ → ℝ

namespace ScorePath

structure Regular (q : ScorePath) : Prop where
  prob : ∀ a ∈ pathInterval, IsProbabilityMeasure (q.law a)
  density : ∀ a ∈ pathInterval, ProjectedDensity id (q.law a) volume (q.pdf a)
  motion : ∀ a ∈ pathInterval, PathField a q.pdf (fun x => q.score a x*q.pdf a x) volume
  flux : ∀ a ∈ pathInterval, SpatialField (q.pdf a) (q.score a) (q.spatial a) (q.speed a)
  center_score : ∀ a ∈ pathInterval, CenterTerm (q.law a) (q.score a)
  center_space : ∀ a ∈ pathInterval, CenterTerm (q.law a) (q.spatial a)
  center_speed : ∀ a ∈ pathInterval, CenterTerm (q.law a) (q.speed a)

variable {I J : Type} [Fintype I] {q : ScorePath} {a : ℝ}

def representative (q : ScorePath) (C : I → I → ℝ) (a : ℝ) :=
  proxyStatistic C (q.score a) (q.spatial a) (q.speed a)

def test (q : ScorePath) (B : J → I → ℝ) (f : ℝ → (J → ℝ) → ℝ) (a : ℝ) :=
  ∫ x, f a (observeRows B x) ∂repetitions I (q.law a)

theorem Regular.lp (h : q.Regular) (ha : a ∈ pathInterval) (C : I → I → ℝ) :
    MemLp (q.representative C a) 2 (repetitions I (q.law a)) := by
  let _ := h.prob a ha
  exact proxy_stat_lp C (h.center_score a ha) (h.center_space a ha) (h.center_speed a ha)

theorem Regular.info (h : q.Regular) (ha : a ∈ pathInterval) (C : I → I → ℝ) :
    (∫ x, q.representative C a x^2 ∂repetitions I (q.law a)) ≤
      diagonalPrice C*(∫ y, q.score a y^2 ∂q.law a)+
      mixingPrice C*proxyVariance (q.law a) (q.spatial a) (q.speed a) := by
  let _ := h.prob a ha
  exact proxy_information C (h.center_score a ha) (h.center_space a ha) (h.center_speed a ha)

theorem Regular.redirect (h : q.Regular) (ha : a ∈ pathInterval)
    {B : J → I → ℝ} {C : I → I → ℝ} (hc : Represents B C)
    {f : (J → ℝ) → ℝ} (mf : Measurable f) (hf : UniformBound f) :
    (∫ x, f (observeRows B x)*pathTotal (q.score a) x ∂repetitions I (q.law a)) =
    ∫ x, f (observeRows B x)*q.representative C a x ∂repetitions I (q.law a) := by
  let _ := h.prob a ha
  exact proxy_weighted_score hc mf hf (h.density a ha)
    (h.center_score a ha) (h.center_space a ha) (h.center_speed a ha) (h.flux a ha)

end ScorePath

end
end V8.RealModel
