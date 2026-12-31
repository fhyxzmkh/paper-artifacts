import V8Math.QuadHorner

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck
set_option maxRecDepth 10000

def mon (z : ℝ) (i : ℕ) := z^i/(i.factorial:ℝ)
/-- Keep the 401-term real sum out of definitional reduction. -/
def series (k : ℕ) (z : ℝ) (n : ℕ) : ℝ :=
  Classical.choose (show ∃ u : ℝ, u = ∑ i ∈ Finset.range n, mon z i*term k i from ⟨_,rfl⟩)

theorem series_def (k : ℕ) (z : ℝ) (n : ℕ) :
    series k z n = ∑ i ∈ Finset.range n, mon z i*term k i :=
  Classical.choose_spec (show ∃ u : ℝ, u = ∑ i ∈ Finset.range n, mon z i*term k i from ⟨_,rfl⟩)

def stage (k x i : ℕ) :=
  series k (arg x) i+mon (arg x) i*ungrid (horner k (x^2) (401-i))

theorem mon_succ (z : ℝ) (i : ℕ) : mon z (i+1) = mon z i*(z/(i+1:ℝ)) := by
  rw [mon,mon,pow_succ,Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ]
  field_simp

theorem stage_step (k x : ℕ) {i : ℕ} (hi : i < 401) :
    |stage k x i-stage k x (i+1)| ≤ mon |arg x| i*(2/S) := by
  let n := 400-i
  have hm : |mon (arg x) i| = mon |arg x| i := by
    rw [mon,mon,abs_div,abs_pow,abs_of_nonneg (by positivity : 0 ≤ (i.factorial:ℝ))]
  have he : stage k x i-stage k x (i+1) = mon (arg x) i*
      (ungrid (horner k (x^2) (n+1))-
      (term k i+arg x/(i+1:ℝ)*ungrid (horner k (x^2) n))) := by
    rw [stage,stage,show 401-i = n+1 by omega,show 401-(i+1) = n by omega,
      mon_succ,series_def,series_def,Finset.sum_range_succ]
    ring
  rw [he,abs_mul,← hm]
  exact mul_le_mul_of_nonneg_left (horner_step k x n i (by omega)) (abs_nonneg _)

theorem error_sum (k x : ℕ) :
    |stage k x 0-stage k x 401| ≤ exp |arg x| * (2/S) := by
  have hm := Finset.sum_le_sum (s := Finset.range 401) (fun i h =>
    stage_step k x (Finset.mem_range.mp h))
  rw [← Finset.sum_mul] at hm
  rw [← Finset.sum_range_sub' (stage k x) 401]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  exact hm.trans (mul_le_mul_of_nonneg_right (Real.sum_le_exp_of_nonneg (abs_nonneg _) 401)
    (by positivity))

theorem arg_bound {x : ℕ} (hx : x ≤ 12*S) : |arg x| ≤ 72 := by
  have he : (x:ℝ) ≤ 12*S := by exact_mod_cast hx
  have hs := grid_pos
  have hh : (x:ℝ)/S ≤ 12 := (div_le_iff₀ hs).mpr he
  rw [arg,abs_of_nonpos (by nlinarith [sq_nonneg ((x:ℝ)/S)])]
  linarith only [pow_le_pow_left₀ (by positivity) hh 2]

theorem stage_start (k x : ℕ) : stage k x 0 = ungrid (horner k (x^2) 401) := by
  simp only [stage,series_def,mon,Finset.range_zero,Finset.sum_empty,pow_zero,
    Nat.factorial_zero,Nat.cast_one,div_one,one_mul,zero_add,Nat.sub_zero]

theorem stage_stop (k x : ℕ) : stage k x 401 = series k (arg x) 401 := by
  simp only [stage,Nat.sub_self,horner,ungrid,Nat.cast_zero,sub_zero,zero_div,mul_zero,add_zero]

theorem stage_cost {x : ℕ} (hx : x ≤ 12*S) : exp |arg x| * (2/S) < 1/10^64 := by
  have he := (Real.exp_le_exp).mpr (arg_bound hx)
  unfold S
  norm_num only [Nat.cast_pow,Nat.cast_ofNat]
  linarith only [grid_exp,he]

theorem cost_rewrite {a b c d u v : ℝ} (ha : a = c) (hb : b = d)
    (hl : |a-b| ≤ u) (hu : u < v) : |c-d| < v := ha ▸ hb ▸ hl.trans_lt hu

theorem horner_error (k : ℕ) {x : ℕ} (hx : x ≤ 12*S) :
    |ungrid (horner k (x^2) 401)-series k (arg x) 401| < 1/10^64 :=
  cost_rewrite (stage_start k x) (stage_stop k x) (error_sum k x) (stage_cost hx)

end QuadCheck

end
end V8.RealModel
