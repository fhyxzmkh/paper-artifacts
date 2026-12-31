import V8Math.PathTranslate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I J : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {p s ρ v : ℝ → ℝ} {B : J → I → ℝ} {C : I → I → ℝ} {f : (J → ℝ) → ℝ}

theorem colScore_lp (j : I) (d : I → ℝ) (hs : CenterTerm P s) (hr : CenterTerm P ρ)
    (hv : CenterTerm P v) : MemLp (colScore j d s ρ v) 2 (repetitions I P) :=
  ((proxy_lp hs.lp j).const_mul _).neg.add (memLp_finsetSum _ fun _ hi =>
    (proxy_prod_lp hr.lp hv.lp hr.meas hv.meas (Finset.mem_erase.mp hi).1).const_mul _)

theorem pathTotal_lp (I : Type) [Fintype I] (hs : CenterTerm P s) :
    MemLp (pathTotal (I := I) s) 2 (repetitions I P) :=
  memLp_finsetSum _ fun i _ => proxy_lp hs.lp i

theorem proxy_difference (C : I → I → ℝ) (s ρ v : ℝ → ℝ) (x : I → ℝ) :
    proxyStatistic C s ρ v x - pathTotal s x =
      ∑ j, colScore j (missedColumn C j) s ρ v x := by
  rw [proxyStatistic,proxyDiagonal,proxyOff,pathTotal,← Finset.sum_sub_distrib,
    ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he :
      (∑ i ∈ Finset.univ.erase j, missedColumn C j i*(ρ (x i)*v (x j))) =
      -∑ i ∈ Finset.univ.erase j, C i j*(ρ (x i)*v (x j)) := by
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [missed_piece,ite_eq_right (Finset.mem_erase.mp hi).1,zero_sub,neg_mul]
  rw [colScore,he,missed_piece,ite_eq_left rfl]
  ring

theorem proxy_weighted_score (hC : Represents B C) (mf : Measurable f) (hf : UniformBound f)
    (hp : ProjectedDensity id P volume p) (hs : CenterTerm P s) (hr : CenterTerm P ρ)
    (hv : CenterTerm P v) (h : SpatialField p s ρ v) :
    (∫ x, f (observeRows B x)*pathTotal s x ∂repetitions I P) =
    ∫ x, f (observeRows B x)*proxyStatistic C s ρ v x ∂repetitions I P := by
  have hu : MemLp (fun x => f (observeRows B x)) 2 (repetitions I P) :=
    (hf.comp (observeRows B)).two (mf.comp (observeRows_meas B))
  have hi : Integrable (fun x => f (observeRows B x)*proxyStatistic C s ρ v x)
      (repetitions I P) := hu.integrable_mul (proxy_stat_lp C hs hr hv)
  have hj : Integrable (fun x => f (observeRows B x)*pathTotal s x)
      (repetitions I P) := hu.integrable_mul (pathTotal_lp _ hs)
  have hk (j : I) : Integrable (fun x => f (observeRows B x)*colScore j (missedColumn C j) s ρ v x)
      (repetitions I P) := hu.integrable_mul (colScore_lp _ _ hs hr hv)
  symm
  rw [← sub_eq_zero,← integral_sub hi hj]
  simp_rw [← mul_sub,proxy_difference,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hk j)]
  exact Finset.sum_eq_zero fun j _ =>
    flux_orthogonal j (missed_null hC j) mf hf hp hs.meas hr.meas hv.meas h

end
end V8.RealModel
