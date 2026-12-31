import V8Math.PathFlux

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I J : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {p s ρ v : ℝ → ℝ} {B : J → I → ℝ} {d : I → ℝ} {f : (J → ℝ) → ℝ}

theorem colScore_meas (j : I) (d : I → ℝ) (ms : Measurable s)
    (mr : Measurable ρ) (mv : Measurable v) : Measurable (colScore j d s ρ v) :=
  ((ms.comp (measurable_pi_apply j)).const_mul _).neg.add
    (Finset.measurable_sum _ fun i _ => (((mr.comp (measurable_pi_apply i)).mul
      (mv.comp (measurable_pi_apply j))).const_mul _))

theorem flux_identity (j : I) (hd : observeRows B d = 0) (f : (J → ℝ) → ℝ)
    (p v : ℝ → ℝ) (t : ℝ) :
    (∫ x, f (observeRows B x)*pathProduct (colFlow j d p v) t x) =
      ∫ x, f (observeRows B x)*(v (x j)*iidPDF I p x) := by
  rw [← integral_add_right_eq_self (fun x => f (observeRows B x)*(v (x j)*iidPDF I p x)) (t • d)]
  simp_rw [col_product,null_shift hd]

theorem flux_orthogonal (j : I) (hd : observeRows B d = 0) (mf : Measurable f)
    (hf : UniformBound f) (hp : ProjectedDensity id P volume p)
    (ms : Measurable s) (mr : Measurable ρ) (mv : Measurable v) (hs : SpatialField p s ρ v) :
    (∫ x, f (observeRows B x)*colScore j d s ρ v x ∂repetitions I P) = 0 := by
  have hm : Measurable (fun x => f (observeRows B x)) := mf.comp (observeRows_meas B)
  have hh := bounded_constant 0 hm (hf.comp (observeRows B))
  have hi := (hh.mul (path_product (col_field hs j d))).integral.2
  have he (t : ℝ) := flux_identity j hd f p v t
  simp only [he,zero_mul,zero_add,col_slope,← mul_assoc] at hi
  rw [iid_expect hp (show Measurable (fun x => f (observeRows B x)*colScore j d s ρ v x) from
    hm.mul (colScore_meas j d ms mr mv))]
  exact hi.unique (hasDerivAt_const _ _)

end
end V8.RealModel
