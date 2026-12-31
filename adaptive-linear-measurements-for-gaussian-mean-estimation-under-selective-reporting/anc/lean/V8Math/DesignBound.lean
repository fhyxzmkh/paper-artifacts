import V8Math.DesignLeverage

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace ScorePath

/-- Per-coordinate bounds used in the fixed-design comparison. -/
structure Budget (q : ScorePath) (w D : ℝ) : Prop where
  weight : w ∈ Ioc (0:ℝ) 1
  nonneg : 0 ≤ D
  score : ∀ a ∈ pathInterval, (∫ x, q.score a x^2 ∂q.law a) ≤ D
  speed : ∀ a ∈ pathInterval,
    proxyVariance (q.law a) (q.spatial a) (q.speed a) ≤ w*D

variable {I J : Type} [Fintype I] {q : ScorePath} {h ε w D : ℝ}

theorem Budget.cost (hb : q.Budget w D) (hq : q.Regular) [Fintype J] {B : J → I → ℝ}
    (ho : OrthoRows B) {a : ℝ} (ha : a ∈ pathInterval) :
    q.information (proxyMatrix B w) a ≤ D*projectionPrice B w := by
  apply (hq.info ha _).trans
  apply (add_le_add (mul_le_mul_of_nonneg_left (hb.score a ha) (diagonal_nonneg _))
    (mul_le_mul_of_nonneg_left (hb.speed a ha) (mixing_nonneg _))).trans
  rw [← proxy_total ho hb.weight.1]
  exact le_of_eq (by ring)

theorem Budget.design (hb : q.Budget w D) (hq : q.Regular) {m : ℕ}
    (A : Fin m → I → ℝ) {f : (Fin m → ℝ) → ℝ}
    (mf : Measurable f) (hf : ∀ y, f y ∈ Icc (-1:ℝ) 1) (hh : 0 < h) :
    h^2*(1-D*designPrice A w) ≤
      (squareRisk (q.law 1) h (fixedOutput A f)+squareRisk (q.law (-1)) (-h) (fixedOutput A f))/2 := by
  obtain ⟨k,_,B,ho,he⟩ := exists_ortho_rows A
  obtain ⟨g,mg,hg,heq⟩ := fixedOutput_transfer he mf hf
  have hu : UniformBound g := ⟨1,zero_le_one,fun x => abs_le.mpr (hg x)⟩
  rw [heq,design_price_eq he ho w]
  exact hq.binary (proxy_represents ho hb.weight.1) mg hu hh (fun _ ha => hb.cost hq ho ha)

theorem Budget.fixed (hb : q.Budget w D) (hq : q.Regular) (N m : ℕ) (hh : h ∈ Ioc (0:ℝ) 1)
    (hp : InBand h ε (q.law 1)) (hm : InBand (-h) ε (q.law (-1))) :
    h^2*(1-D*m) ≤ fixedMinimax N m ε := by
  refine fixed_pair_lower ⟨by linarith [hh.1],hh.2⟩ hp hm ?_
  intro A f mf hf
  apply le_trans _ (hb.design hq A mf hf hh.1)
  exact mul_le_mul_of_nonneg_left (sub_le_sub_left
    (mul_le_mul_of_nonneg_left (design_price_range A hb.weight).2 hb.nonneg) _) (sq_nonneg _)

end ScorePath

end
end V8.RealModel
