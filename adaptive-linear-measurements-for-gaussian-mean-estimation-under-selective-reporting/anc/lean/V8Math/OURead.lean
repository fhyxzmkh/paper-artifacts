import V8Math.OUIndependent
import V8Math.SchurProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {u : I → HeatDatum}
    (hu : ∀ i, (∫ x, (u i).f x ∂standardG) = 1)

def ouMeans (u : I → HeatDatum) (i : I) := scalarMean (u i)

theorem ouRead_int (u : I → HeatDatum) (t : ℝ) (w : I → ℝ) :
    Integrable (fun x => ouValue u t x * rowRead w (ouScore u t x)^2) (gaussianRows I) := by
  have hm : Measurable (fun x => rowRead w (ouScore u t x)) := by
    unfold rowRead
    exact Finset.measurable_sum _ fun i _ => (ouScore_meas u t i).const_mul _
  have hb : UniformBound (fun x => rowRead w (ouScore u t x)) :=
    UniformBound.sum (u := fun i x => w i * ouScore u t x i)
      (fun i => (UniformBound.const _).mul (ouScore_bdd _ _ _))
  exact hb.sq.mul_integrable (hm.pow_const _) ((ouValue_bdd u t).integrable (ouValue_meas u t))

theorem ouRead_expand (u : I → HeatDatum) (t : ℝ) (w : I → ℝ) :
    (∫ x, ouValue u t x * rowRead w (ouScore u t x)^2 ∂gaussianRows I) =
      ∑ i, ∑ j, w i*w j*(∫ x, ouValue u t x*(ouScore u t x i*ouScore u t x j)
        ∂gaussianRows I) := by
  have hi (i j : I) :
      Integrable (fun x => w i*w j*(ouValue u t x*(ouScore u t x i*ouScore u t x j)))
        (gaussianRows I) :=
    (((ouScore_bdd u t i).mul (ouScore_bdd u t j)).mul_integrable
      ((ouScore_meas _ _ _).mul (ouScore_meas _ _ _))
      ((ouValue_bdd u t).integrable (ouValue_meas u t))).const_mul _
  have he (x) : ouValue u t x*rowRead w (ouScore u t x)^2 =
      ∑ i, ∑ j, w i*w j*(ouValue u t x*(ouScore u t x i*ouScore u t x j)) := by
    rw [rowRead,sq,Finset.sum_mul_sum]
    simp only [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  simp_rw [he]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ fun j _ => hi i j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_congr rfl fun _ _ => integral_const_mul _ _

include hu

theorem ouRead_second (t : ℝ) (w : I → ℝ) :
    (∫ x, ouValue u t x * rowRead w (ouScore u t x)^2 ∂gaussianRows I) ≤
      rowRead w (ouMeans u)^2+∑ i, w i^2*scalarInfo (u i) t := by
  classical
  rw [ouRead_expand,rowRead,sq,Finset.sum_mul_sum,← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have hs (j : I) : w i*w j*(∫ x, ouValue u t x*(ouScore u t x i*ouScore u t x j)
      ∂gaussianRows I) ≤
      w i*ouMeans u i*(w j*ouMeans u j)+(if j=i then w i^2*scalarInfo (u i) t else 0) := by
    by_cases he : j=i
    · subst j
      rw [ouScore_square hu,ite_eq_left rfl,← sq]
      exact le_add_of_nonneg_left (mul_self_nonneg _)
    rw [ite_eq_right he,add_zero,ouScore_pair hu t i j (Ne.symm he),ouMeans,ouMeans]
    exact le_of_eq (by ring)
  have hh := Finset.sum_le_sum (s := Finset.univ) fun j _ => hs j
  rw [Finset.sum_add_distrib,Finset.sum_ite_eq',ite_eq_left (Finset.mem_univ _)] at hh
  exact hh

theorem ouInformation_le_sum {n : ℕ} {B : Fin n → I → ℝ} (ho : OrthoRows B) (t : ℝ) :
    ouInformation B u t ≤ vectorEnergy (ouMeans u)+∑ i, leverage B i*scalarInfo (u i) t := by
  have he (w : I → ℝ) : vectorEnergy (pathProjection B w) = ∑ j, rowRead (B j) w^2 :=
    projection_as_reads (show SameRowSpace B B from rfl) ho w
  refine (ouInformation_le B u t).trans ?_
  simp only [ouField,he,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => ouRead_int u t (B j))]
  refine (Finset.sum_le_sum (fun j _ => ouRead_second hu t (B j))).trans ?_
  rw [Finset.sum_add_distrib,← he]
  refine add_le_add (pathProjection_contract _ _) (le_of_eq ?_)
  rw [Finset.sum_comm]
  simp only [leverage,Finset.sum_mul]

end
end V8.RealModel
