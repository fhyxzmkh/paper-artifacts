import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series
import Mathlib.Algebra.BigOperators.Expect
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

noncomputable section
open scoped Classical BigOperators
open Finset
namespace Certificate


abbrev Cube (n : ℕ) := Fin n → Bool

variable {n : ℕ}

def front (b : Bool) (x : Cube n) : Cube (n+1) := Fin.cons b x

theorem split_average (f : Cube (n+1) → ℝ) :
    (𝔼 x, f x) = ((𝔼 x, f (front true x)) + (𝔼 x, f (front false x))) / 2 := by
  let e : Bool × Cube n ≃ Cube (n+1) := Fin.consEquiv (fun _ => Bool)
  rw [expect_eq_sum_div_card,← e.sum_comp f,Fintype.sum_prod_type,Fintype.sum_bool,
    expect_eq_sum_div_card,expect_eq_sum_div_card,card_univ,card_univ,← Fintype.card_congr e,
    Fintype.card_prod,Fintype.card_bool]
  change ((∑ x : Cube n, f (front true x)) + ∑ x : Cube n, f (front false x)) / _ = _
  push_cast
  ring

def Osc (f : Cube n → ℝ) (w : Fin n → ℝ) : Prop :=
  ∀ i x y, (∀ j, j ≠ i → x j = y j) → |f x - f y| ≤ 2 * w i

theorem osc_tail {f : Cube (n+1) → ℝ} {w : Fin (n+1) → ℝ} (h : Osc f w) (b : Bool) :
    Osc (fun x => f (front b x)) (fun i => w i.succ) := by
  intro i x y hx
  apply h i.succ
  intro j
  cases j using Fin.cases with
  | zero => simp [front]
  | succ j => simp [front]; exact hx j

theorem osc_first {f : Cube (n+1) → ℝ} {w : Fin (n+1) → ℝ} (h : Osc f w) :
    |(𝔼 x, f (front true x)) - (𝔼 x, f (front false x))| ≤ 2 * w 0 := by
  have hp (x : Cube n) : |f (front true x) - f (front false x)| ≤ 2 * w 0 := by
    apply h
    intro j
    cases j using Fin.cases <;> simp [front]
  rw [← expect_sub_distrib]
  exact abs_le.mpr ⟨by
    simpa using expect_le_expect (s := univ) (fun x _ => (abs_le.mp (hp x)).1),by
    simpa using expect_le_expect (s := univ) (fun x _ => (abs_le.mp (hp x)).2)⟩

theorem two_mgf (x y v t w : ℝ) (h : |x-y| ≤ 2*w) :
    (Real.exp (t*x+v) + Real.exp (t*y+v))/2 ≤
      Real.exp (t*((x+y)/2)+v+t^2*w^2/2) := by
  let z := t*((x-y)/2)
  let m := t*((x+y)/2)+v
  have hz : z^2 ≤ t^2*w^2 := by
    unfold z
    rw [mul_pow]
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [← sq_abs,abs_div,abs_of_pos (by norm_num : (0:ℝ)<2)]
    exact pow_le_pow_left₀ (by positivity) (by linarith) _
  calc
    _ = Real.exp m * Real.cosh z := by
      rw [Real.cosh_eq,← mul_div_assoc,mul_add,← Real.exp_add,← Real.exp_add,
        show m+z=t*x+v by unfold m z;ring,show m+ -z=t*y+v by unfold m z;ring]
    _ ≤ Real.exp m * Real.exp (t^2*w^2/2) := by
      exact mul_le_mul_of_nonneg_left ((Real.cosh_le_exp_half_sq _).trans
        (Real.exp_le_exp.mpr (by linarith))) (Real.exp_pos _).le
    _ = _ := (Real.exp_add _ _).symm


theorem cube_mgf (f : Cube n → ℝ) (w : Fin n → ℝ) (h : Osc f w) (t : ℝ) :
    (𝔼 x, Real.exp (t*f x)) ≤ Real.exp (t*(𝔼 x, f x)+t^2*(∑ i, w i ^ 2)/2) := by
  induction n with
  | zero => simp [expect_eq_sum_div_card,Cube]
  | succ n ih =>
    rw [split_average,split_average f,Fin.sum_univ_succ]
    have ht := ih _ _ (osc_tail h true)
    have hf := ih _ _ (osc_tail h false)
    apply le_trans (div_le_div_of_nonneg_right (add_le_add ht hf) (by norm_num : (0:ℝ)≤2))
    apply (two_mgf _ _ _ _ _ (osc_first h)).trans
    apply Real.exp_le_exp.mpr
    exact le_of_eq (by ring)


/-- The event may be any subset of the indicated upper tail. -/
theorem cube_tail (P : Cube n → Prop) [DecidablePred P] {f : Cube n → ℝ} {w : Fin n → ℝ}
    (h : Osc f w) {v t : ℝ} (ht : 0 < t) (hv : ∑ i, w i ^ 2 ≤ v)
    (hp : ∀ x, P x → (𝔼 y, f y) + t*v ≤ f x) :
    ((univ.filter P).card:ℝ) ≤ Real.exp (-(t^2/2)*v) * Fintype.card (Cube n) := by
  let m := (𝔼 y, f y)
  let r := Real.exp (t*(m+t*v))
  have hr : 0 < r := Real.exp_pos _
  have h1 : ((univ.filter P).card:ℝ) * r ≤ ∑ x, Real.exp (t*f x) := by
    rw [← nsmul_eq_mul,← sum_const]
    apply (sum_le_sum (fun i hi => Real.exp_le_exp.mpr
      (mul_le_mul_of_nonneg_left (hp i (mem_filter.mp hi).2) ht.le))).trans
    exact sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => (Real.exp_pos _).le)
  have h2 := cube_mgf f w h t
  rw [expect_eq_sum_div_card,card_univ,div_le_iff₀ (by positivity)] at h2
  apply le_of_mul_le_mul_right _ hr
  apply (h1.trans h2).trans
  rw [mul_right_comm _ (Fintype.card (Cube n):ℝ) r]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  unfold r m
  rw [← Real.exp_add, Real.exp_le_exp]
  nlinarith only [mul_le_mul_of_nonneg_left hv (sq_nonneg t)]

#print axioms cube_tail

end Certificate