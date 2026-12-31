import V8Math.RangeEnergy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {v : NNReal} {f g : ℝ → ℝ} {l : ℕ}

def sliceRadius {N : ℕ} (k : Fin N) := (k.val:ℝ)+2
def sliceIndex (v : NNReal) (x : ℝ) := ⌊|√(v:ℝ)*x|⌋₊

def sliced (v : NNReal) (f : ℝ → ℝ) {N : ℕ} (k : Fin N) (x : ℝ) :=
  if k.val = sliceIndex v x then f x else 0

def partialShift (v : NNReal) (f : ℝ → ℝ) (N : ℕ) :=
  rangePart (sliced v f (N := N)) Finset.univ

def rangePenalty (v : NNReal) (l : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  f x^2 * roundWeight l (2+|√(v:ℝ)*x|)

theorem sliceIndex_meas (v : NNReal) (k : ℕ) : MeasurableSet {x | k = sliceIndex v x} := by
  have he : {x | k = sliceIndex v x} =
      (fun x => |√(v:ℝ)*x|) ⁻¹' Ico (k:ℝ) ((k:ℝ)+1) := by
    ext x
    exact eq_comm.trans (Nat.floor_eq_iff (abs_nonneg _))
  rw [he]
  exact (show Measurable (fun x : ℝ => |√(v:ℝ)*x|) by fun_prop) measurableSet_Ico

theorem slice_family (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG) (N : ℕ) :
    RangeFamily sliceRadius (sliced v f (N := N)) := by
  constructor
  · intro k;unfold sliceRadius;linarith [Nat.cast_nonneg (α := ℝ) k.val]
  · intro k
    exact Measurable.ite (sliceIndex_meas v k.val) mf measurable_const
  · intro k
    have he : sliced v f k = {x | k.val = sliceIndex v x}.indicator f := by
      funext u
      by_cases h : k.val = sliceIndex v u <;> simp [sliced,Set.indicator,h]
    rw [he]
    exact hf.indicator (sliceIndex_meas v k.val).nullMeasurableSet
  · intro k u hu
    rw [sliced,ite_eq_right]
    intro he
    have ha := Nat.lt_floor_add_one |√(v:ℝ)*u|
    rw [← show k.val = ⌊|√(v:ℝ)*u|⌋₊ from he,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)] at ha
    have hh : 1/2 ≤ √(v:ℝ) := by
      apply le_of_sq_le_sq _ (Real.sqrt_nonneg _)
      rw [Real.sq_sqrt v.coe_nonneg];linarith
    unfold sliceRadius at hu
    nlinarith [mul_le_mul_of_nonneg_right hh (abs_nonneg u)]
  · intro u i j hij
    unfold sliced
    split
    · rename_i hi
      rw [ite_eq_right (fun hj => hij (Fin.ext (hi.trans hj.symm))),mul_zero]
    · rw [zero_mul]

theorem slice_sum (v : NNReal) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    partialShift v f N x = if sliceIndex v x < N then f x else 0 := by
  unfold partialShift rangePart
  by_cases h : sliceIndex v x < N
  · let k : Fin N := ⟨sliceIndex v x,h⟩
    rw [ite_eq_left h,Finset.sum_eq_single_of_mem k (Finset.mem_univ _)]
    · rw [sliced,ite_eq_left (show k.val = sliceIndex v x from rfl)]
    · intro i _ hi
      rw [sliced,ite_eq_right (show i.val ≠ sliceIndex v x from fun he => hi (Fin.ext he))]
  · rw [ite_eq_right h]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [sliced,ite_eq_right (show i.val ≠ sliceIndex v x from fun he => h (he ▸ i.isLt))]

theorem slice_budget_point (v : NNReal) (l : ℕ) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    (∑ k : Fin N, roundWeight l (sliceRadius k) * sliced v f k x ^ 2) ≤
      rangePenalty v l f x := by
  have hh : 1 ≤ 2+|√(v:ℝ)*x| := by linarith [abs_nonneg (√(v:ℝ)*x)]
  have hw := zero_lt_one.trans_le (roundWeight_one l hh)
  by_cases h : sliceIndex v x < N
  · let k : Fin N := ⟨sliceIndex v x,h⟩
    have he (i : Fin N) (_ : i ∈ Finset.univ) (hi : i ≠ k) :
        roundWeight l (sliceRadius i)*sliced v f i x ^ 2 = 0 := by
      simp [sliced,show i.val ≠ sliceIndex v x from fun ha => hi (Fin.ext ha)]
    rw [Finset.sum_eq_single_of_mem k (Finset.mem_univ _) he,sliced,ite_eq_left
      (show k.val = sliceIndex v x from rfl),rangePenalty,mul_comm (f x^2)]
    refine mul_le_mul_of_nonneg_right (roundWeight_mono _ ?_ ?_) (sq_nonneg _)
    · unfold sliceRadius;linarith [Nat.cast_nonneg (α := ℝ) k.val]
    · unfold sliceRadius k sliceIndex
      linarith [Nat.floor_le (abs_nonneg (√(v:ℝ)*x))]
  · rw [Finset.sum_eq_zero]
    · unfold rangePenalty;positivity
    · intro i _
      simp [sliced,show i.val ≠ sliceIndex v x from fun he => h (he ▸ i.isLt)]

theorem slice_budget (v : NNReal) (l : ℕ) (f : ℝ → ℝ) (N : ℕ)
    (h : RangeFamily sliceRadius (sliced v f (N := N)))
    (hi : Integrable (rangePenalty v l f) standardG) :
    rangeBudget l sliceRadius (sliced v f (N := N)) ≤ ∫ x, rangePenalty v l f x ∂standardG := by
  have hm (k : Fin N) (_ : k ∈ Finset.univ) :=
    (h.lp k).integrable_sq.const_mul (roundWeight l (sliceRadius k))
  have he := integral_mono (integrable_finsetSum _ hm) hi (slice_budget_point v l f N)
  rw [integral_finsetSum _ hm] at he
  simp only [integral_const_mul] at he
  exact he

end
end V8.RealModel
