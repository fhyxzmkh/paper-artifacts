import V8Math.BatchDraw
import V8Math.ConditionalGaussian
import V8Math.RegressRow

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {n : ℕ}

theorem projectionRow_sq {B : K → I → ℝ} (h : OrthoBlock B) (i : I) (x : I → ℝ) :
    spanPart B x i ^ 2 ≤ ∑ j, x j ^ 2 := by
  rw [spanPart_read]
  have hv : ∑ j, projectionRow B i j^2 ≤ 1 := by
    simp only [sq]
    exact (h.projection_norm i).trans_le (h.leverage_bound i)
  exact (Finset.sum_mul_sq_le_sq_mul_sq Finset.univ _ _).trans
    (mul_le_of_le_one_left (Finset.sum_nonneg fun _ _ => sq_nonneg _) hv)

theorem adaptive_span_lp {X : Type} [MeasurableSpace X] {P : Measure X}
    {x : X → I → ℝ} (hx : ∀ i, MemLp (fun y => x y i) 2 P)
    {f : X → ℝ} (hm : Measurable f) (hb : ∀ y, f y^2 ≤ ∑ i, x y i^2) :
    MemLp f 2 P := by
  apply (memLp_two_iff_integrable_sq hm.aestronglyMeasurable).mpr
  have hi : Integrable (fun y => ∑ i, x y i^2) P :=
    integrable_finsetSum _ fun i _ => (hx i).integrable_sq
  exact hi.mono' (hm.pow_const (2:ℕ)).aestronglyMeasurable
    (ae_of_all _ fun y => by rw [Real.norm_of_nonneg (sq_nonneg _)];exact hb y)

theorem batchGain_lp {B : (Fin n → ℝ) → K → I → ℝ} {t : (I → ℝ) → Fin n → ℝ}
    (mb : Measurable B) (mt : Measurable t) (hb : ∀ a, OrthoBlock (B a)) (i : I) (r : ℝ) :
    MemLp (fun x => batchGain B i r (t x) x) 2 (gaussianRows I) := by
  have hm : Measurable (fun x => spanPart (B (t x)) x i) := by
    have h := (batchGain_meas mb i 1).comp (mt.prodMk measurable_id)
    simpa only [Function.comp_def,Function.uncurry_apply_pair,batchGain,one_mul,id_eq] using h
  have hv := adaptive_span_lp (x := id) (P := gaussianRows I)
    (fun j => standardG_memLp.comp_measurePreserving (gaussianCoord j)) hm
    (fun x => projectionRow_sq (hb (t x)) i x)
  exact hv.const_mul r

theorem latentCoord_law (i : I) {r s : ℝ} (hrs : r^2+s^2=1) :
    MeasurePreserving (latentCoord i r s) (PairReference I) standardG := by
  have hp := (gaussianCoord i).prod (gaussianCoord i)
  exact (measurePreserving_fst.comp (planeRotate_preserving hrs)).comp hp

theorem innovation_variance {a b : I → ℝ} {d u : ℝ}
    (hd : 0 < d) (ha : rowRead a a = d) (hb : rowRead b b = u)
    (hc : rowRead b a = u) : 0 ≤ u-u^2/d :=
  (regression_moments hd ha hb hc 0).1

end
end V8.RealModel
