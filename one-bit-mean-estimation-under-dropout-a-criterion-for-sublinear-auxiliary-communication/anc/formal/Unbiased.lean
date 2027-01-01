import Count
open Finset MeasureTheory
noncomputable section
namespace Dropout
set_option maxHeartbeats 1500000

theorem bern_ends (m : ℕ) (h : ℕ → ℝ) : bern 0 m h = h 0 ∧ bern 1 m h = h m := by
  induction m generalizing h with
  | zero => exact ⟨rfl,rfl⟩
  | succ m ih => simp [bern,(ih h).1,(ih (fun j => h (j+1))).2]

theorem bern_difference (m : ℕ) (p : ℝ) (h : ℕ → ℝ) :
    bern p m (fun i => h (i+1))-bern p m h = bern p m (fun i => h (i+1)-h i) := by
  induction m generalizing h with
  | zero => rfl
  | succ m ih =>
    simp only [bern]
    rw [← ih h,← ih (fun i => h (i+1))]
    ring

/-- Includes m=0. In particular it applies to the multiplicity in
    a single occupied cell for the adjacent-pair experiment. -/
theorem uniform_count_integral (m : ℕ) (h : ℕ → ℝ) :
    (∫ p in (0:ℝ)..1, bern p m h) = (∑ i ∈ range (m+1), h i)/((m:ℝ)+1) := by
  let H := fun i => ∑ j ∈ range i, h j
  have hs (i : ℕ) : H (i+1)-H i = h i := by simp [H,sum_range_succ]
  have hd (x : ℝ) : HasDerivAt (fun p => bern p (m+1) H) (((m:ℝ)+1)*bern x m h) x := by
    have hx := bern_derivative x (m+1) H
    simp only [deltaH,Nat.add_sub_cancel,bern_difference,hs,Nat.cast_add_one] at hx
    exact hx
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (f:=fun p => bern p (m+1) H) (f':=fun p => ((m:ℝ)+1)*bern p m h)
    (a:=0) (b:=1) (fun x _ => hd x) (((bern_continuous m h).intervalIntegrable _ _).const_mul _)
  rw [intervalIntegral.integral_const_mul,(bern_ends _ _).2,(bern_ends _ _).1] at he
  have h0 : H 0=0 := by simp [H]
  rw [h0,sub_zero,mul_comm] at he
  exact (eq_div_iff (by positivity : (m:ℝ)+1 ≠ 0)).mpr he

def balance (zs : List ℝ) (h : ℕ → ℝ) (p : ℝ) :=
  (p-1/2)*deriv (fun t => tilted p t zs h) 0

theorem balance_integral (zs : List ℝ) (h : ℕ → ℝ) (z : ℝ)
    (hz : zs.sum=z*zs.length) :
    (∫ p in (0:ℝ)..1, balance zs h p) =
      z*((∑ j ∈ range (zs.length+1), h j)/((zs.length:ℝ)+1) -
        (h 0 + h zs.length)/2) := by
  have he := count_identity zs h 0 z (by norm_num) hz
  simp only [sub_zero,mul_zero,div_one,uniform_count_integral,
    (bern_ends zs.length h).1,(bern_ends zs.length h).2] at he
  exact he

/-- w indexes the finite public design atoms. The slope lists and
    decoder tables may depend arbitrarily on the entire atom. -/
theorem exact_cancellation {Ω : Type*} (A : Finset Ω) (w z : Ω → ℝ)
    (zs : Ω → List ℝ) (h : Ω → ℕ → ℝ) (baseline : ℝ → ℝ)
    (hz : ∀ i ∈ A, (zs i).sum=z i*(zs i).length)
    (hu : ∀ p t : ℝ, ∑ i ∈ A, w i*tilted p t (zs i) (h i) = baseline p) :
    (∑ i ∈ A, w i*(z i*((∑ j ∈ range ((zs i).length+1), h i j) /
      (((zs i).length:ℝ)+1) - (h i 0 + h i (zs i).length)/2))) = 0 := by
  have hb (p : ℝ) : (∑ i ∈ A, w i*balance (zs i) (h i) p) = 0 := by
    have hh := HasDerivAt.fun_sum (u:=A)
      (A:=fun i t => w i*tilted p t (zs i) (h i))
      (A':=fun i => w i*deriv (fun t => tilted p t (zs i) (h i)) 0)
      (fun i _ => ((tilt_derivative p (zs i) (h i)).differentiableAt.hasDerivAt).const_mul (w i))
    have he : (fun t => ∑ i ∈ A, w i*tilted p t (zs i) (h i)) = fun _ : ℝ => baseline p :=
      funext (hu p)
    rw [he] at hh
    have hx := hh.unique (hasDerivAt_const (0:ℝ) (baseline p))
    unfold balance
    simp_rw [mul_left_comm (w _) (p-1/2)]
    rw [← mul_sum,hx,mul_zero]
  have hi (i) (_ : i ∈ A) :
      IntervalIntegrable (fun p => w i*balance (zs i) (h i) p) volume 0 1 := by
    apply IntervalIntegrable.const_mul
    apply Continuous.intervalIntegrable
    unfold balance
    simp_rw [fun x => (tilt_derivative x (zs i) (h i)).deriv]
    unfold deltaH
    exact (continuous_id.sub continuous_const).mul
      (continuous_const.mul ((bern_continuous _ _).sub (bern_continuous _ _)))
  have hi' := intervalIntegral.integral_finsetSum hi
  simp_rw [hb] at hi'
  have he (i) (hA : i ∈ A) := balance_integral (zs i) (h i) (z i) (hz i hA)
  rw [← show (∑ i ∈ A, w i*(∫ p in (0:ℝ)..1, balance (zs i) (h i) p)) =
      (∑ i ∈ A, w i*(z i*((∑ j ∈ range ((zs i).length+1), h i j) /
        (((zs i).length:ℝ)+1) - (h i 0 + h i (zs i).length)/2))) from
        sum_congr rfl fun i hA => by rw [he i hA]]
  simp only [intervalIntegral.integral_const_mul] at hi'
  rw [← hi']
  simp

end Dropout

#print axioms Dropout.bern_ends
#print axioms Dropout.bern_difference
#print axioms Dropout.uniform_count_integral
#print axioms Dropout.balance_integral
#print axioms Dropout.exact_cancellation
