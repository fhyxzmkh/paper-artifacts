import V8Math.ComplexFrame
import V8Math.CapEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] {B : κ → Option ι → ℝ} {f : ℝ → ℂ} {p : ℝ}

def leverageTest (f : ℝ → ℂ) (p : ℝ) (z : ℂ) : ℝ :=
  if 0 < p then ‖capEntire f z‖^(2*(1/p)) else 1

def columnTest (B : κ → Option ι → ℝ) (f : ℝ → ℂ) : Option ι → ℂ → ℝ
  | none => fun _ => 1
  | some i => leverageTest f (leverage B (some i))

theorem columnTest_cont (B : κ → Option ι → ℝ) (hf : MemLp f 2 standardG) (i : Option ι) :
    Continuous (columnTest B f i) := by
  cases i with
  | none => exact continuous_const
  | some i =>
    by_cases hp : 0 < leverage B (some i)
    · simp only [columnTest,show leverageTest f (leverage B (some i)) =
        fun z => ‖capEntire f z‖^(2*(1/leverage B (some i))) by funext z;rw [leverageTest,ite_eq_left hp]]
      exact (capEntire_differentiable hf).continuous.norm.rpow_const (fun _ => .inr (by positivity))
    · have he : columnTest B f (some i) = fun _ => 1 := by
        funext z
        rw [columnTest,leverageTest,ite_eq_right hp]
      rw [he]; exact continuous_const

theorem columnTest_nonneg (B : κ → Option ι → ℝ) (f : ℝ → ℂ) (i : Option ι) (z : ℂ) :
    0 ≤ columnTest B f i z := by
  cases i with
  | none => exact zero_le_one
  | some i =>
    rw [columnTest,leverageTest]
    split <;> positivity

theorem leverageTest_mean (f : ℝ → ℂ) (hp : 0 < p) :
    (∫ z, leverageTest f p ((√p:ℂ)*z) ∂complexG) = capPhi f (1/p) := by
  have he (z : ℂ) : z/(√(1/p):ℂ) = (√p:ℂ)*z := by
    rw [Real.sqrt_div zero_le_one,Real.sqrt_one,Complex.ofReal_div,Complex.ofReal_one]
    simp [div_eq_mul_inv,mul_comm]
  simp only [capPhi,leverageTest,ite_eq_left hp,capEntire,he]

theorem leverage_inverse (hp : 0 < p) (hu : p ≤ 1/2) : 2 ≤ 1/p :=
  (le_div_iff₀ hp).mpr (by linarith)

theorem columnTest_int (hl : ∀ i, leverage B (some i) ≤ 1/2)
    (hf : MemLp f 2 standardG) (hm : (∫ x, f x ∂standardG) = 0) (i : Option ι) :
    Integrable (fun z : ℂ => columnTest B f i ((√(leverage B i):ℂ)*z)) complexG := by
  cases i with
  | none => exact integrable_const 1
  | some i =>
    by_cases hp : 0 < leverage B (some i)
    · by_contra hn
      have hh := capPhi_ge_one (leverage_inverse hp (hl i)) hf hm
      rw [← leverageTest_mean f hp] at hh
      exact (not_lt.mpr hh) (by
        change ¬ Integrable (fun z : ℂ => leverageTest f (leverage B (some i))
          ((√(leverage B (some i)):ℂ)*z)) complexG at hn
        rw [integral_undef hn];norm_num)
    · simp only [columnTest,leverageTest,ite_eq_right hp]
      exact integrable_const 1

theorem null_column {i : Option ι} (hp : ¬ 0 < leverage B i) (z : κ → ℂ) :
    complexColumn B z i = 0 := by
  have hz : leverage B i = 0 := le_antisymm (not_lt.mp hp) (leverage_nonneg B i)
  have he (j) : B j i = 0 := by
    have h : B j i ^ 2 ≤ leverage B i :=
      Finset.single_le_sum (f := fun j => B j i ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ j)
    nlinarith only [hz,h]
  simp [complexColumn,he]

theorem columnTest_power (B : κ → Option ι → ℝ) (hm : (∫ x, f x ∂standardG) = 0)
    (z : κ → ℂ) (i : ι) :
    columnTest B f (some i) (complexColumn B z (some i)) ^ leverage B (some i) =
      ‖capEntire f (complexColumn B z (some i))‖ ^ 2 := by
  rw [columnTest,leverageTest]
  split
  next hp =>
    rw [← Real.rpow_mul (norm_nonneg _),mul_assoc,one_div,inv_mul_cancel₀ hp.ne',
      mul_one,Real.rpow_two]
  next hp =>
    rw [null_column hp,capEntire_zero hm,norm_one,one_pow,Real.one_rpow]

end
end V8.RealModel
