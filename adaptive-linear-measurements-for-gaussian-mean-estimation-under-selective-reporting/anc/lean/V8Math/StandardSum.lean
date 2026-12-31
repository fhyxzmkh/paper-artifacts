import V8Math.ScoreEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def sumRow (b : ℕ) (_ : Fin b) := (√(b:ℝ))⁻¹

def standardSum (b : ℕ) (y : Fin b → ℝ) := rowRead (sumRow b) y

theorem standardSum_eq (b : ℕ) (y : Fin b → ℝ) :
    standardSum b y = (∑ i, y i)/√(b:ℝ) := by
  rw [standardSum,rowRead,div_eq_inv_mul,Finset.mul_sum]
  rfl

theorem sumRow_norm {b : ℕ} (hb : 0 < b) : (∑ i, sumRow b i ^ 2) = 1 := by
  simp only [sumRow,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,inv_pow,
    Real.sq_sqrt (Nat.cast_nonneg b)]
  exact mul_inv_cancel₀ (by positivity)

theorem standardSum_preserving {b : ℕ} (hb : 0 < b) :
    MeasurePreserving (standardSum b) (gaussianRows (Fin b)) standardG := by
  have ho : OrthoRows (fun _ : Unit => sumRow b) := by
    intro j k
    simpa only [Subsingleton.elim j k,↓reduceIte,sq] using sumRow_norm hb
  exact (gaussianCoord ()).comp (gaussianRows_preserving ho)

theorem sumRow_weight {b : ℕ} (hb : 0 < b) (t : ℝ) (y : Fin b → ℝ) :
    shiftLikelihood t (standardSum b y) = ∏ i, shiftLikelihood (t/√(b:ℝ)) (y i) := by
  have h : t • sumRow b = fun _ => t/√(b:ℝ) := by
    funext i
    simp only [Pi.smul_apply,sumRow,smul_eq_mul,div_eq_mul_inv]
  have he : ∑ i, (t • sumRow b) i ^ 2 = t^2 := by
    simp only [Pi.smul_apply,smul_eq_mul,mul_pow,← Finset.mul_sum,sumRow_norm hb,mul_one]
  calc
    _ = rowWeight (t • sumRow b) y := by
      rw [rowWeight,rowRead_scale,he]
      rfl
    _ = _ := by rw [h,rowWeight_product]

def tensorTerm {K : Type} [CommMonoid K] (b : ℕ) (f : ℝ → K) (y : Fin b → ℝ) :=
  ∏ i, f (y i)

theorem tensorTerm_lp (b : ℕ) {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    MemLp (tensorTerm b f) 2 (gaussianRows (Fin b)) := by
  have hm : AEStronglyMeasurable (tensorTerm b f) (gaussianRows (Fin b)) :=
    (Integrable.fintype_prod (μ := fun _ : Fin b => standardG) (f := fun _ => f)
      (fun _ => hf.integrable (by norm_num))).aestronglyMeasurable
  apply (memLp_two_iff_integrable_sq hm).mpr
  simp only [tensorTerm,← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : Fin b => standardG) (f := fun _ z => f z^2)
    (fun _ => hf.integrable_sq)

theorem tensorTerm_square (b : ℕ) (f : ℝ → ℝ) :
    (∫ y, tensorTerm b f y ^ 2 ∂gaussianRows (Fin b)) = (∫ z, f z^2 ∂standardG)^b := by
  simp only [tensorTerm,← Finset.prod_pow,gaussianRows]
  rw [integral_fintype_prod_eq_pow (fun z => f z ^ 2),Fintype.card_fin]

open ContinuousLinearMap

def sumTensor {b : ℕ} (hb : 0 < b) {f : ℝ → ℝ} (hf : MemLp f 2 standardG) : LineL2 :=
  adjoint (pullL2 (standardSum_preserving hb)) ((tensorTerm_lp b hf).toLp _)

theorem sumTensor_bound {b : ℕ} (hb : 0 < b) {f : ℝ → ℝ} (hf : MemLp f 2 standardG) :
    ‖sumTensor hb hf‖ ≤ ‖hf.toLp f‖^b := by
  let T := pullL2 (standardSum_preserving hb)
  have hT : ‖T‖ ≤ 1 := LinearIsometry.norm_toContinuousLinearMap_le _
  have hn : ‖(tensorTerm_lp b hf).toLp _‖ = ‖hf.toLp f‖^b := by
    apply (sq_eq_sq₀ (norm_nonneg _) (by positivity : 0 ≤ ‖hf.toLp f‖^b)).mp
    rw [← realLp_square,tensorTerm_square,realLp_square hf]
    ring
  apply le_trans ((adjoint T).le_opNorm _)
  rw [hn,adjoint.norm_map]
  exact mul_le_of_le_one_left (by positivity) hT

theorem sumTensor_transform {b : ℕ} (hb : 0 < b) {f : ℝ → ℝ} (hf : MemLp f 2 standardG)
    (t : ℝ) : inner ℝ (tiltVector t) (sumTensor hb hf) =
      (∫ y, f y * shiftLikelihood (t/√(b:ℝ)) y ∂standardG)^b := by
  rw [sumTensor,adjoint_inner_right,L2.inner_def]
  have h := integral_fintype_prod_eq_pow (ι := Fin b) (μ := standardG)
    (fun y => f y * shiftLikelihood (t/√(b:ℝ)) y)
  rw [Fintype.card_fin] at h
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [pullL2_rep (standardSum_preserving hb) (shiftLikelihood_lp t),
    (tensorTerm_lp b hf).coeFn_toLp] with y hi hj
  simp only [tiltVector,RCLike.inner_apply,conj_trivial,hi,hj,sumRow_weight hb,
    tensorTerm,Finset.prod_mul_distrib]

end
end V8.RealModel
