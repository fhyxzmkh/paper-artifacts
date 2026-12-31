import V8Math.SearchVisit

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section
namespace Search

theorem visitProbability_insert {d : ℕ} {path : Finset (Fin d)} {j : Fin d}
    (hj : j ∉ path) (q : Fin d → ℝ) :
    visitProbability (insert j path) q = q j*visitProbability path q := by
  simp [visitProbability,hj]

theorem visitProbability_mem {d : ℕ} (path : Finset (Fin d)) {q : Fin d → ℝ}
    (hq : ∀ j, q j ∈ Icc (0:ℝ) 1) :
    visitProbability path q ∈ Icc (0:ℝ) 1 := by
  constructor
  · exact Finset.prod_nonneg fun j _ => (hq j).1
  · unfold visitProbability
    rw [← Finset.prod_const_one (s:=path)]
    gcongr
    · exact fun j _ => (hq j).1
    · exact (hq _).2

def branchProbability (children : ℕ) (pass : Bool) : ℝ :=
  if pass then 1 else 1/(2*children)

theorem branchProbability_mem {g : ℕ} (hg : 0 < g) (pass : Bool) :
    branchProbability g pass ∈ Ioc (0:ℝ) 1 := by
  have hg' : 1 ≤ (g:ℝ) := by exact_mod_cast hg
  cases pass
  · simp only [branchProbability,Bool.false_eq_true,ite_false,mem_Ioc]
    refine ⟨by positivity,(div_le_one (by positivity)).mpr (by linarith)⟩
  · norm_num [branchProbability]

theorem conditional_child_cost {g : ℕ} (hg : 0 < g) {p : ℝ} (hp : p ∈ Icc (0:ℝ) 1)
    (pass : Bool) : (g:ℝ)*p*branchProbability g pass ≤ p/2 + (if pass then (g:ℝ) else 0) := by
  have hg' : 0 < (g:ℝ) := by exact_mod_cast hg
  cases pass
  · simp only [branchProbability,Bool.false_eq_true,ite_false,add_zero]
    field_simp
    exact le_rfl
  · simp only [branchProbability,ite_true,mul_one]
    have h := mul_le_mul_of_nonneg_left hp.2 hg'.le
    linarith only [h,hp.1]

/-- Summing the continuation recurrence pays a factor of at most two. -/
theorem cumulative_level_cost {u extra : ℕ → ℝ}
    (hu : ∀ j, 0 ≤ u j) (hstep : ∀ j, u (j+1) ≤ u j/2+extra j) (r : ℕ) :
    (∑ j ∈ Finset.range r, u j) ≤ 2*u 0+2*(∑ j ∈ Finset.range r, extra j) := by
  have hf (r : ℕ) :
      (∑ j ∈ Finset.range r, u j)+2*u r ≤ 2*u 0+2*(∑ j ∈ Finset.range r, extra j) := by
    induction r with
    | zero => simp
    | succ r ih =>
      rw [Finset.sum_range_succ,Finset.sum_range_succ]
      linarith only [ih,hstep r]
  linarith only [hf r,hu r]

/-- A geometrically increasing node score yields a geometric envelope
for the sum of the exponentially rare expensive expansions. -/
theorem level_exp_cost_le {D α : ℝ} (hD : 0 < D) (hα : 0 < α) (r : ℕ)
    {y : ℕ → ℝ} (hy : ∀ j < r, (2:ℝ)^j*D ≤ y j) :
    (∑ j ∈ Finset.range r, 2*y j*exp (-α*y j)) ≤
      (4/α)*(exp (-α*D/2)/(1-exp (-α*D/2))) := by
  let p := exp (-α*D/2)
  have hp0 : 0 < p := exp_pos _
  have hp1 : p < 1 := exp_lt_one_iff.mpr (by nlinarith only [mul_pos hα hD])
  have hsum : (∑ j ∈ Finset.range r, p^(j+1)) ≤ p/(1-p) := by
    simp_rw [pow_succ',← Finset.mul_sum]
    rw [geom_sum_eq hp1.ne]
    have hn := pow_nonneg hp0.le r
    have he : (p^r-1)/(p-1) = (1-p^r)/(1-p) := by
      rw [← neg_sub (p^r) 1,← neg_sub p 1,neg_div_neg_eq]
    rw [he,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ (sub_pos.mpr hp1).le
    nlinarith only [mul_nonneg hp0.le hn]
  calc
    _ ≤ ∑ j ∈ Finset.range r, (4/α)*p^(j+1) := by
      apply Finset.sum_le_sum
      intro j hj
      have hpow : ∀ l : ℕ, (l:ℝ)+1 ≤ 2^l := by
        intro l
        induction l with
        | zero => norm_num
        | succ l ih =>
          rw [Nat.cast_succ,pow_succ]
          linarith only [ih,show 0 ≤ (l:ℝ) by positivity]
      have hY := (mul_le_mul_of_nonneg_right (hpow j) hD.le).trans (hy j (Finset.mem_range.mp hj))
      have hx := add_one_le_exp (α*y j/2)
      have hx' : y j ≤ (2/α)*exp (α*y j/2) := by
        rw [show 2/α*exp (α*y j/2) = (2*exp (α*y j/2))/α by ring,le_div_iff₀ hα]
        linarith only [hx]
      calc
        _ ≤ (4/α)*exp (-α*y j/2) := by
          calc
            _ ≤ 2*((2/α)*exp (α*y j/2))*exp (-α*y j) := by
              gcongr
            _ = _ := by
              rw [show 2*(2/α*exp (α*y j/2))*exp (-α*y j) =
                (4/α)*(exp (α*y j/2)*exp (-α*y j)) by ring,← exp_add,
                show α*y j/2 + (-α*y j) = -α*y j/2 by ring]
        _ ≤ _ := by
          apply mul_le_mul_of_nonneg_left _ (by positivity)
          dsimp [p]
          rw [← exp_natCast_mul]
          apply exp_le_exp.mpr
          push_cast
          nlinarith only [mul_le_mul_of_nonneg_left hY hα.le]
    _ ≤ _ := by
      rw [← Finset.mul_sum]
      exact mul_le_mul_of_nonneg_left hsum (by positivity)

end Search
end
end V8.RealModel

