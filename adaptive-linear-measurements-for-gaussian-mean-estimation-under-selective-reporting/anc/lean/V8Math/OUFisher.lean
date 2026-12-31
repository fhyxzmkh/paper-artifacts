import V8Math.OUSeen
import V8Math.OURate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} (B : Fin n → I → ℝ) (u : I → HeatDatum)

def ouInformation (t : ℝ) :=
  ∫ x, ouValue u t x * vectorEnergy (ouSeen B u t x) ∂gaussianRows I

theorem ouSeen_cross (t : ℝ) (i : I) :
    (∫ x, ouValue u t x*ouField B u t x i*ouSeen B u t x i ∂gaussianRows I) =
    (∫ x, ouValue u t x*ouSeen B u t x i^2 ∂gaussianRows I) := by
  let F := ouFieldMass B u t i
  let G := fun x => ouSeen B u t x i
  have mG : Measurable G := ouSeen_meas _ _ _ _
  have bG : UniformBound G := ouSeen_bdd _ _ _ _
  have he := spanAverage_test B (ouFieldMass_meas B u t i)
    ((ouFieldMass_bdd _ _ _ _).integrable (ouFieldMass_meas _ _ _ _)) mG bG
    (ouSeen_visible _ _ _ _)
  have hv : Visible B (fun x => G x^2) := by
    intro x y
    exact congrArg (· ^ 2) (ouSeen_visible B u t i x y)
  have he' := spanAverage_test B (ouValue_meas u t)
    ((ouValue_bdd _ _).integrable (ouValue_meas _ _)) (mG.pow_const 2) bG.sq hv
  refine he.symm.trans (Eq.trans ?_ he')
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  change spanAverage B F x*G x = ouDensity B u t x * G x^2
  have hh : G x = spanAverage B F x / ouDensity B u t x := rfl
  rw [hh]
  have hp := ouDensity_pos B u t x
  field_simp

theorem weighted_vector_int {X : Type} [MeasurableSpace X] {P : Measure X} [IsFiniteMeasure P]
    {F : X → ℝ} {G : X → I → ℝ} (mf : Measurable F) (bf : UniformBound F)
    (mg : ∀ i, Measurable (fun x => G x i)) (bg : ∀ i, UniformBound (fun x => G x i)) :
    Integrable (fun x => F x*vectorEnergy (G x)) P := by
  have h : UniformBound (fun x => vectorEnergy (G x)) := by
    simp_rw [vectorEnergy_eq]
    exact UniformBound.sum (u := fun i x => G x i^2) fun i => (bg i).sq
  exact (bf.mul h).integrable (mf.mul (vectorEnergy_meas.comp (Measurable.of_eval mg)))

theorem ouSeen_identity (t : ℝ) :
    (∫ x, ouValue u t x*rowRead (ouField B u t x) (ouSeen B u t x) ∂gaussianRows I) =
      ouInformation B u t := by
  have hi (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun x => ouValue u t x*ouField B u t x i*ouSeen B u t x i) (gaussianRows I) :=
    (ouSeen_bdd B u t i).mul_integrable (ouSeen_meas _ _ _ _)
      ((ouFieldMass_bdd _ _ _ _).integrable (ouFieldMass_meas _ _ _ _))
  have hj (i : I) (_ : i ∈ Finset.univ) :
      Integrable (fun x => ouValue u t x*ouSeen B u t x i^2) (gaussianRows I) :=
    (ouSeen_bdd B u t i).sq.mul_integrable ((ouSeen_meas _ _ _ _).pow_const _)
      ((ouValue_bdd _ _).integrable (ouValue_meas _ _))
  simp only [ouInformation,vectorEnergy_eq,rowRead,Finset.mul_sum,
    ← mul_assoc (ouValue _ _ _) (ouField _ _ _ _ _)]
  rw [integral_finsetSum _ hi,integral_finsetSum _ hj]
  exact Finset.sum_congr rfl (fun i _ => ouSeen_cross B u t i)

theorem ouInformation_le (t : ℝ) :
    ouInformation B u t ≤ ∫ x, ouValue u t x*vectorEnergy (ouField B u t x) ∂gaussianRows I := by
  have hi : Integrable (fun x => ouValue u t x * vectorEnergy (ouField B u t x)) (gaussianRows I) :=
    weighted_vector_int (ouValue_meas u t) (ouValue_bdd u t) (ouField_meas B u t) (ouField_bdd B u t)
  have hj : Integrable (fun x => ouValue u t x * vectorEnergy (ouSeen B u t x)) (gaussianRows I) :=
    weighted_vector_int (ouValue_meas u t) (ouValue_bdd u t) (ouSeen_meas B u t) (ouSeen_bdd B u t)
  have h := ouSeen_identity B u t
  have hle (x) : ouValue u t x*rowRead (ouField B u t x) (ouSeen B u t x) ≤
      (ouValue u t x*vectorEnergy (ouField B u t x)+
        ouValue u t x*vectorEnergy (ouSeen B u t x))/2 := by
    rw [← mul_add,mul_div_assoc]
    exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (rowRead_budget _ _)) (ouValue_pos _ _ _).le
  have hk : Integrable (fun x => ouValue u t x * rowRead (ouField B u t x) (ouSeen B u t x))
      (gaussianRows I) := by
    simp only [rowRead,Finset.mul_sum]
    apply integrable_finsetSum
    intro i _
    exact ((ouField_bdd B u t i).mul (ouSeen_bdd B u t i)).mul_integrable
      ((ouField_meas _ _ _ _).mul (ouSeen_meas _ _ _ _))
      ((ouValue_bdd _ _).integrable (ouValue_meas _ _))
  have ht := integral_mono hk ((hi.add hj).div_const 2) hle
  rw [integral_div] at ht
  simp only [Pi.add_apply] at ht
  rw [integral_add hi hj] at ht
  unfold ouInformation at h ⊢
  linarith only [h,ht]

theorem ou_deBruijn (t : ℝ) :
    HasDerivAt (ouEntropy B u) (-(Real.sin t*Real.cos t)*ouInformation B u t) t := by
  have h := ouEntropy_deriv B u t
  rw [ouSpeed_weak u (G := ouSeen B u t) (ouDensity_axis B u t)] at h
  simp_rw [ouScore_seen,ouSeen_identity] at h
  exact h

end
end V8.RealModel
