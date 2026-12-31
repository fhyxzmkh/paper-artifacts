import V8Math.LikelihoodBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι : Type} [Fintype ι]

def interaction (t : ℝ) (S : Finset ι) (y : Option ι → ℝ) :=
  ∏ i ∈ S, (signalExcess t (y (some i)):ℂ)
def inputDegree (t : ℝ) (j : ℕ) (y : Option ι → ℝ) :=
  ∑ S ∈ Finset.univ.powersetCard j, interaction t S y

theorem interaction_lp (t : ℝ) (S : Finset ι) :
    MemLp (interaction t S) 2 (gaussianRows (Option ι)) := by
  classical
  let g : Option ι → ℝ → ℂ
    | none => fun _ => 1
    | some i => fun x => if i ∈ S then (signalExcess t x:ℂ) else 1
  have hg (i) : MemLp (g i) 2 standardG := by
    cases i with
    | none => exact memLp_const _
    | some i =>
      by_cases h : i ∈ S
      · simp only [g,ite_eq_left h]
        exact (signalExcess_lp t).ofReal
      · simp only [g,ite_eq_right h]
        exact memLp_const _
  have he : interaction t S = fun y => ∏ i, g i (y i) := by
    funext y
    simp only [Fintype.prod_option,g,one_mul,Finset.prod_ite_mem,Finset.univ_inter]
    rfl
  rw [he]
  exact gaussian_complex_product_lp hg

theorem inputDegree_lp (t : ℝ) (j : ℕ) :
    MemLp (inputDegree (ι := ι) t j) 2 (gaussianRows (Option ι)) :=
  memLp_finsetSum _ (fun S _ => interaction_lp t S)

theorem inputDegree_zero (t : ℝ) (y : Option ι → ℝ) : inputDegree t 0 y = 1 := by
  simp [inputDegree,interaction]

theorem inputDegree_one (t : ℝ) (y : Option ι → ℝ) :
    inputDegree t 1 y = ∑ i, (signalExcess t (y (some i)):ℂ) := by
  simp [inputDegree,Finset.powersetCard_one,Finset.sum_map,interaction]

theorem inputDegree_expansion (t : ℝ) (ζ : ℂ) (y : Option ι → ℝ) :
    (∏ i, (1+ζ*(signalExcess t (y (some i)):ℂ))) =
      ∑ j ∈ Finset.range (Fintype.card ι+1), ζ^j*inputDegree t j y := by
  rw [Finset.prod_one_add,Finset.sum_powerset,Finset.card_univ]
  apply Finset.sum_congr rfl
  intro j _
  rw [inputDegree,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  rw [Finset.prod_mul_distrib,Finset.prod_const,(Finset.mem_powersetCard.mp hS).2]
  rfl

def degreeVector (ι : Type) [Fintype ι] (t : ℝ) (j : ℕ) : ComplexL2 (Option ι) :=
  (inputDegree_lp t j).toLp _

theorem degreeVector_expansion (ι : Type) [Fintype ι] (t : ℝ) (ζ : ℂ) :
    productVector (tensorWithGaussian_lp ι (cap_one_lp (signalC_lp t ζ))) =
      ∑ j ∈ Finset.range (Fintype.card ι+1), ζ^j • degreeVector ι t j := by
  let g := fun j => ζ^j • degreeVector ι t j
  have h (j : ℕ) : ∀ᵐ y ∂gaussianRows (Option ι), g j y = ζ^j * inputDegree t j y := by
    filter_upwards [Lp.coeFn_smul (ζ^j) (degreeVector ι t j),
      (inputDegree_lp (ι := ι) t j).coeFn_toLp] with y hy hy'
    exact hy.trans (congrArg (fun v => ζ^j*v) hy')
  apply Lp.ext
  filter_upwards [(gaussian_complex_product_lp (tensorWithGaussian_lp ι
    (cap_one_lp (signalC_lp t ζ)))).coeFn_toLp,Lp.coeFn_finsetSum (Finset.range (Fintype.card ι+1)) g,
    ae_all_iff.mpr h] with y hy hy' hh
  rw [Finset.sum_apply] at hy'
  refine hy.trans (Eq.trans ?_ hy'.symm)
  simp only [Fintype.prod_option,tensorWithGaussian,one_mul,signalC,hh,inputDegree_expansion]

end
end V8.RealModel
