import Paper.SwapCharacteristic
import Mathlib.Analysis.Calculus.ContDiff.RestrictScalars

set_option autoImplicit false

namespace Paper

open scoped BigOperators Topology
open Set Filter

noncomputable def logTaylorCoefficient (f : ℝ → ℂ) (k : ℕ) (x : ℝ) : ℂ :=
  iteratedDeriv k (fun s => Complex.log (f s)) x / (k.factorial : ℂ)

theorem comp_log_contDiffAt {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) {x : ℝ}
    (hx : f x ∈ Complex.slitPlane) : ContDiffAt ℝ ((⊤ : ENat) : WithTop ENat) (fun s => Complex.log (f s)) x := by
  have hlog : AnalyticAt ℝ Complex.log (f x) := (analyticAt_clog hx).restrictScalars
  exact hlog.contDiffAt.comp x hf.contDiffAt

theorem iteratedDeriv_log_leibniz {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) {x : ℝ}
    (hx : f x ∈ Complex.slitPlane) (n : ℕ) :
    iteratedDeriv (n+1) f x = ∑ i ∈ Finset.range (n+1),
      (n.choose i : ℂ) * iteratedDeriv i f x *
        iteratedDeriv (n-i+1) (fun s => Complex.log (f s)) x := by
  let g (s : ℝ) := Complex.log (f s)
  have hEv : f * deriv g =ᶠ[𝓝 x] deriv f := by
    filter_upwards [hf.continuous.continuousAt (x := x) (Complex.isOpen_slitPlane.mem_nhds hx)] with y hy
    have hdf := (hf.differentiable (by simp) y).hasDerivAt
    have hlog := (hdf.clog_real hy).deriv
    change f y * deriv g y = deriv f y
    rw [show deriv g y = (f y)⁻¹ * deriv f y from by simpa only [div_eq_inv_mul] using hlog, ← mul_assoc,
      mul_inv_cancel₀ (Complex.slitPlane_ne_zero hy), one_mul]
  have hg₀ := comp_log_contDiffAt hf hx
  have hg : ContDiffAt ℝ n (deriv g) x := hg₀.derivWithin (by simp)
  calc
    _ = iteratedDeriv n (deriv f) x := by rw [iteratedDeriv_succ']
    _ = iteratedDeriv n (f * deriv g) x := (hEv.iteratedDeriv_eq n).symm
    _ = _ := by
      rw [iteratedDeriv_mul (hf.contDiffAt.of_le (by simp)) hg]
      simp only [← iteratedDeriv_succ', g]

private theorem choose_mul_shifted_factorial {i n : ℕ} (hi : i ≤ n) :
    ((n.choose i : ℂ) * (i.factorial : ℂ) * ((n-i+1).factorial : ℂ)) /
      ((n+1).factorial : ℂ) = (n-i+1 : ℕ) / ((n+1 : ℕ) : ℂ) := by
  have h : (n.choose i : ℂ) * (i.factorial : ℂ) * ((n-i).factorial : ℂ) =
      (n.factorial : ℂ) := by exact_mod_cast Nat.choose_mul_factorial_mul_factorial hi
  have h₁ : (n.factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have h₂ : ((n+1 : ℕ) : ℂ) ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero n)
  calc
    _ = (((n-i+1 : ℕ) : ℂ) * ((n.choose i : ℂ)*(i.factorial : ℂ)*((n-i).factorial : ℂ))) /
        (((n+1 : ℕ) : ℂ) * (n.factorial : ℂ)) := by
      rw [Nat.factorial_succ, Nat.factorial_succ, Nat.cast_mul, Nat.cast_mul]
      ring
    _ = _ := by rw [h]; field_simp

/-- The exact recurrence for logarithm Taylor coefficients, obtained from the
Leibniz formula applied to the characteristic times the derivative of its log. -/
theorem logTaylorCoefficient_recurrence {f : ℝ → ℂ} (hf : ContDiff ℝ ((⊤ : ENat) : WithTop ENat) f) {x : ℝ}
    (hx : f x ∈ Complex.slitPlane) (n : ℕ) :
    iteratedDeriv (n+1) f x / (f x * ((n+1).factorial : ℂ)) =
      logTaylorCoefficient f (n+1) x +
        ∑ i ∈ Finset.range n,
          (((n-i : ℕ) : ℂ) / ((n+1 : ℕ) : ℂ)) *
            (iteratedDeriv (i+1) f x / (f x * ((i+1).factorial : ℂ))) *
              logTaylorCoefficient f (n-i) x := by
  have hx₀ : f x ≠ 0 := Complex.slitPlane_ne_zero hx
  rw [iteratedDeriv_log_leibniz hf hx n, Finset.sum_div, Finset.sum_range_succ']
  refine (add_comm _ _).trans ?_
  congr 1
  · simp only [Nat.choose_zero_right, Nat.cast_one, iteratedDeriv_zero, one_mul, Nat.sub_zero,
      logTaylorCoefficient]
    have hfac : ((n+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n+1)
    field_simp
  · apply Finset.sum_congr rfl
    intro i hi
    have hi' : i+1 ≤ n := by have := Finset.mem_range.mp hi; omega
    have hr : n-(i+1)+1 = n-i := by omega
    have hfac : ((i+1).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (i+1)
    have hfac' : ((n-i).factorial : ℂ) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero (n-i)
    have hh := choose_mul_shifted_factorial hi'
    rw [hr] at hh ⊢
    rw [← hh]
    unfold logTaylorCoefficient
    field_simp

end Paper

