import V8Math.StandardSum
import Mathlib.Analysis.Normed.Ring.InfiniteSum

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- A real power series converging everywhere, whose coefficients below
    the stated degree vanish. -/
def StartsAt (k : ℕ) (F : ℝ → ℝ) : Prop :=
  ∃ c : ℕ → ℝ, (∀ n < k, c n = 0) ∧ ∀ t, HasSum (fun n => c n * t^n) (F t)

theorem StartsAt.mul {k l : ℕ} {F G : ℝ → ℝ} (h : StartsAt k F) (h' : StartsAt l G) :
    StartsAt (k+l) (fun t => F t * G t) := by
  obtain ⟨c,hc,hF⟩ := h
  obtain ⟨d,hd,hG⟩ := h'
  refine ⟨fun n => ∑ i ∈ Finset.range (n+1), c i*d (n-i),?_,?_⟩
  · intro n hn
    apply Finset.sum_eq_zero
    intro i hi
    by_cases he : i < k
    · rw [hc i he,zero_mul]
    · have hi' := Finset.mem_range.mp hi
      rw [hd (n-i) (by omega),mul_zero]
  · intro t
    have hh := hasSum_sum_range_mul_of_summable_norm
      (hF t).summable.norm (hG t).summable.norm
    rw [(hF t).tsum_eq,(hG t).tsum_eq] at hh
    apply hh.congr_fun
    intro n
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun i hi => ?_
    have hi' := Finset.mem_range.mp hi
    rw [mul_mul_mul_comm (c i) (t^i),← pow_add,Nat.add_sub_of_le (by omega : i ≤ n)]

theorem StartsAt.pow {k : ℕ} {F : ℝ → ℝ} (h : StartsAt k F) (j : ℕ) :
    StartsAt (j*k) (fun t => F t ^ j) := by
  induction j with
  | zero =>
    simp only [Nat.zero_mul,pow_zero]
    refine ⟨fun n => if n=0 then 1 else 0,fun n hn => by omega,?_⟩
    intro t
    apply (hasSum_ite_eq 0 (1:ℝ)).congr_fun
    intro n
    by_cases hn : n = 0 <;> simp [hn]
  | succ j ih =>
    simp only [Nat.succ_mul,pow_succ]
    exact ih.mul h

theorem StartsAt.scale {k : ℕ} {F : ℝ → ℝ} (h : StartsAt k F) (s : ℝ) :
    StartsAt k (fun t => F (s*t)) := by
  obtain ⟨c,hc,hF⟩ := h
  refine ⟨fun n => c n*s^n,fun n hn => by simp only [hc n hn,zero_mul],fun t => ?_⟩
  apply (hF (s*t)).congr_fun
  intro n
  rw [mul_pow,mul_assoc]

theorem StartsAt.coeff {k : ℕ} {F : ℝ → ℝ} (h : StartsAt k F) {v : ℕ → ℝ}
    (hv : ∀ t, HasSum (fun n => v n * tiltSeriesTerm t n) (F t)) {j : ℕ} (hj : j < k) :
    v j = 0 := by
  obtain ⟨c,hc,hF⟩ := h
  have he := tiltSeries_unique hv (b := fun n => c n*√(n.factorial:ℝ)) (fun t => by
    apply (hF t).congr_fun
    intro n
    unfold tiltSeriesTerm
    field_simp)
  simp only [he,hc j hj,zero_mul]

theorem negative_square_exp_order :
    StartsAt 0 (fun t => Real.exp (-t^2/2)) := by
  let c := fun n : ℕ => if n % 2 = 0 then ((-1:ℝ)/2)^(n/2)/(n/2).factorial else 0
  refine ⟨c,fun _ hn => by omega,fun t => ?_⟩
  let F := fun n => c n*t^n
  have he : HasSum (fun n => F (2*n)) (Real.exp (-t^2/2)) := by
    apply (exp_series_sum _).congr_fun
    intro n
    have hd : 2*n / 2 = n := by omega
    have hm : 2*n % 2 = 0 := by omega
    simp only [F,c,hm,↓reduceIte,hd,pow_mul]
    rw [show -t^2/2 = ((-1:ℝ)/2)*t^2 by ring,mul_pow]
    ring
  have ho : HasSum (fun n => F (2*n+1)) 0 := by
    have e (n : ℕ) : F (2*n+1) = 0 := by
      simp [F,c]
    simp_rw [e]
    exact hasSum_zero
  simpa only [add_zero] using he.even_add_odd (f := F) ho

end
end V8.RealModel
