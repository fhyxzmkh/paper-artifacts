import V8Math.ProxyCross
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

structure CenterTerm (P : Measure ℝ) (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  lp : MemLp f 2 P
  zero : (∫ u, f u ∂P) = 0

variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {s f g : ℝ → ℝ} {i j : I}

def proxyDiagonal (C : I → I → ℝ) (s : ℝ → ℝ) (x : I → ℝ) :=
  ∑ i, C i i*s (x i)

def proxyOff (C : I → I → ℝ) (f g : ℝ → ℝ) (x : I → ℝ) :=
  ∑ j, ∑ i ∈ Finset.univ.erase j, C i j*(f (x i)*g (x j))

def proxyStatistic (C : I → I → ℝ) (s f g : ℝ → ℝ) (x : I → ℝ) :=
  proxyDiagonal C s x - proxyOff C f g x

omit [IsProbabilityMeasure P] in
theorem proxy_variance_le (hf : MemLp f 2 P) (hg : MemLp g 2 P) :
    proxyVariance P f g ≤ 2*proxySquare P f g := by
  have hh := pow_le_pow_left₀ (abs_nonneg _) (integral_cauchy hf hg) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (f x))),
    Real.sq_sqrt (integral_nonneg (fun x => sq_nonneg (g x)))] at hh
  unfold proxyVariance proxySquare proxyReverse
  linarith only [hh]

theorem proxy_diag_lp (C : I → I → ℝ) (hs : CenterTerm P s) :
    MemLp (proxyDiagonal C s) 2 (repetitions I P) :=
  memLp_finsetSum _ fun i _ => (proxy_lp hs.lp i).const_mul _

theorem proxy_off_lp (C : I → I → ℝ) (hf : CenterTerm P f) (hg : CenterTerm P g) :
    MemLp (proxyOff C f g) 2 (repetitions I P) :=
  memLp_finsetSum _ fun _ _ => memLp_finsetSum _ fun _ hi =>
    (proxy_prod_lp hf.lp hg.lp hf.meas hg.meas (Finset.mem_erase.mp hi).1).const_mul _

theorem proxy_stat_lp (C : I → I → ℝ) (hs : CenterTerm P s)
    (hf : CenterTerm P f) (hg : CenterTerm P g) :
    MemLp (proxyStatistic C s f g) 2 (repetitions I P) :=
  (proxy_diag_lp C hs).sub (proxy_off_lp C hf hg)

variable {u : (I → ℝ) → ℝ}

theorem proxy_diag_test (C : I → I → ℝ) (hs : CenterTerm P s) (hu : MemLp u 2 (repetitions I P)) :
    (∫ x, u x*proxyDiagonal C s x ∂repetitions I P) =
    ∑ i, C i i*(∫ x, u x*s (x i) ∂repetitions I P) := by
  have hi (i : I) : Integrable (fun x => u x*s (x i)) (repetitions I P) :=
    hu.integrable_mul (proxy_lp hs.lp i)
  simp_rw [proxyDiagonal,Finset.mul_sum,mul_left_comm (u _) (C _ _)]
  rw [integral_finsetSum _ (fun i _ => (hi i).const_mul _)]
  simp_rw [integral_const_mul]

theorem proxy_off_test (C : I → I → ℝ) (hf : CenterTerm P f) (hg : CenterTerm P g)
    (hu : MemLp u 2 (repetitions I P)) :
    (∫ x, u x*proxyOff C f g x ∂repetitions I P) =
    ∑ j, ∑ i ∈ Finset.univ.erase j,
      C i j*(∫ x, u x*(f (x i)*g (x j)) ∂repetitions I P) := by
  have hi (j i : I) (h : i ∈ Finset.univ.erase j) :
      Integrable (fun x => C i j*(u x*(f (x i)*g (x j)))) (repetitions I P) :=
    (show Integrable (fun x => u x*(f (x i)*g (x j))) (repetitions I P) from
      hu.integrable_mul (proxy_prod_lp hf.lp hg.lp hf.meas hg.meas (Finset.mem_erase.mp h).1)).const_mul _
  simp_rw [proxyOff,Finset.mul_sum,mul_left_comm (u _) (C _ _)]
  rw [integral_finsetSum _ (fun j _ => integrable_finsetSum _ (hi j))]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_finsetSum _ (hi j)]
  simp_rw [integral_const_mul]

end
end V8.RealModel
