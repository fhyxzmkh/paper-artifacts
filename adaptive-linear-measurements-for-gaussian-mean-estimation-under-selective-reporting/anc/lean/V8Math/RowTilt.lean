import V8Math.CorrelationKernel
import V8Math.GaussianRemainder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ]

def rowWeight (w : ι → ℝ) (x : ι → ℝ) :=
  Real.exp (rowRead w x - (∑ i, w i^2)/2)

theorem rowWeight_product (w x : ι → ℝ) :
    rowWeight w x = ∏ i, shiftLikelihood (w i) (x i) := by
  simp only [shiftLikelihood,← Real.exp_sum,Finset.sum_sub_distrib,← Finset.sum_div,rowWeight,
    rowRead]

theorem rowWeight_lp (w : ι → ℝ) : MemLp (rowWeight w) 2 (gaussianRows ι) := by
  unfold rowWeight
  simp_rw [Real.exp_sub,div_eq_mul_inv]
  exact (rowExp_one_lp w).mul_const _

abbrev RowsL2 (ι : Type) [Fintype ι] := Lp ℝ 2 (gaussianRows ι)
def rowTilt (w : ι → ℝ) : RowsL2 ι := (rowWeight_lp w).toLp _

theorem rowTilt_inner (w v : ι → ℝ) :
    inner ℝ (rowTilt w) (rowTilt v) = Real.exp (rowRead w v) := by
  rw [L2.inner_def]
  have e : (fun x => inner ℝ (rowTilt w x) (rowTilt v x)) =ᵐ[gaussianRows ι]
      fun x => Real.exp (rowRead w v)*rowWeight (w+v) x := by
    filter_upwards [(rowWeight_lp w).coeFn_toLp,(rowWeight_lp v).coeFn_toLp] with x hw hv
    simp only [rowTilt,RCLike.inner_apply,conj_trivial,hw,hv,rowWeight,← Real.exp_add]
    have hsum : (∑ i, (w+v) i ^2) =
        (∑ i, w i^2) + 2*rowRead w v + ∑ i, v i^2 := by
      simp only [rowRead,Finset.mul_sum,← Finset.sum_add_distrib,Pi.add_apply]
      exact Finset.sum_congr rfl fun i _ => by ring
    have hrow : rowRead (w+v) x = rowRead w x + rowRead v x := by
      simp [rowRead,add_mul,Finset.sum_add_distrib]
    rw [hsum,hrow]
    congr 1
    ring
  rw [integral_congr_ae e,integral_const_mul]
  have ht (t : ℝ) : (∫ u, shiftLikelihood t u ∂standardG) = 1 := (standardG_tilt t).2
  simp_rw [rowWeight_product]
  rw [gaussianRows,integral_fintype_prod_eq_prod (fun i => shiftLikelihood ((w+v) i))]
  simp [ht]

theorem rowTilt_ext {x y : RowsL2 ι}
    (h : ∀ w, inner ℝ (rowTilt w) x = inner ℝ (rowTilt w) y) : x = y := by
  apply inner_total_ext (gaussian_exp_span ι)
  intro w
  let c := Real.exp ((∑ i, w i^2)/2)
  have he : expVector w = c • rowTilt w := by
    apply Lp.ext
    filter_upwards [(rowExp_one_lp w).coeFn_toLp,(rowWeight_lp w).coeFn_toLp,
      Lp.coeFn_smul c (rowTilt w)] with z hz hw hs
    rw [hs]
    change _ = c * rowTilt w z
    rw [rowTilt,hw,expVector,hz]
    unfold c rowWeight
    rw [← Real.exp_add]
    congr 1
    ring
  rw [he,inner_smul_left,inner_smul_left,h]

theorem rowWeight_observe {b : κ → ι → ℝ} (ho : OrthoRows b) (w : κ → ℝ) (x : ι → ℝ) :
    rowWeight w (observeRows b x) = rowWeight (rowMix b w) x := by
  rw [rowWeight,rowWeight,rowRead_mix,ortho_mix_energy ho]
  rfl

end
end V8.RealModel
