import V8Math.ScreenCorrectionLaw
import V8Math.QuadGrid

open Real MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxRecDepth 6500
set_option maxHeartbeats 1800000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

open QuadCheck

private theorem exp_ten_ninth_ge_three : (3:ℝ) < exp (10/9) := by
  have he := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ)≤10/9) 6
  have h : (3:ℝ) < ∑ i ∈ Finset.range 6, ((10/9:ℝ)^i)/(i.factorial:ℝ) := by
    norm_num [Finset.sum_range_succ,Nat.factorial]
  exact h.trans_le he

private theorem rank_shortage_weight {n k : ℕ} (hk : k ≤ 28) {p : ℝ}
    (hp : p ∈ Icc 0 1) :
    Ranks.chance n (Iio k) p ≤ (3:ℝ)^27*(1-p+p/3)^n := by
  let f := fun j : ℕ => if j ∈ Iio k then (1:ℝ) else 0
  have hCount : (∫ y : Reports n, f (Ranks.below y p) ∂uniformSample n) = Ranks.chance n (Iio k) p := by
    rw [← one_mul (Ranks.chance n (Iio k) p),← Ranks.chance_integral]
    apply integral_congr_ae (ae_of_all _ ?_)
    intro y
    by_cases hy : Ranks.below y p ∈ Iio k <;> simp [f,hy] <;> simpa only [mem_Iio,not_lt] using hy
  rw [← hCount,below_statistic_integral n hp f]
  unfold f
  calc
    _ ≤ ∑ j ∈ Finset.range (n+1), (3:ℝ)^27*((1/3:ℝ)^j*Ranks.binWeight n j p) := by
      apply Finset.sum_le_sum
      intro j _
      have hWeight : 0 ≤ Ranks.binWeight n j p := by
        unfold Ranks.binWeight
        exact mul_nonneg (mul_nonneg (Nat.cast_nonneg _) (pow_nonneg hp.1 _))
          (pow_nonneg (sub_nonneg.mpr hp.2) _)
      have hPos : 0 ≤ (3:ℝ)^27*((1/3:ℝ)^j*Ranks.binWeight n j p) := by positivity
      by_cases hj : j < k
      · rw [ite_eq_left (show j ∈ Iio k from hj),one_mul]
        have hj' : j ≤ 27 := by omega
        have hP : (3:ℝ)^j ≤ (3:ℝ)^27 := pow_le_pow_right₀ (by norm_num) hj'
        have hI : (1/3:ℝ)^j*(3:ℝ)^j = 1 := by rw [← mul_pow]; norm_num
        calc
          _ = (3:ℝ)^j*((1/3:ℝ)^j*Ranks.binWeight n j p) := by
            rw [← mul_assoc,mul_comm ((3:ℝ)^j),hI,one_mul]
          _ ≤ _ := mul_le_mul_of_nonneg_right hP (mul_nonneg (by positivity) hWeight)
      · rw [ite_eq_right (show j ∉ Iio k from hj),zero_mul]
        exact hPos
    _ = _ := by
      rw [← Finset.mul_sum,add_comm (1-p)]
      congr 1
      rw [add_pow]
      apply Finset.sum_congr rfl
      intro j _
      unfold Ranks.binWeight
      rw [div_eq_mul_inv,mul_pow]
      ring

theorem uniform_rank_shortage {n k : ℕ} (hn : 100 ≤ n) (hk : k ≤ 28) :
    (uniformSample n).real (Ranks.event n (Iio k) (100/(n:ℝ))) < exp (-36) := by
  have hN : (100:ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n:ℝ) := by linarith only [hN]
  let p := (100:ℝ)/n
  have hp : p ∈ Icc (0:ℝ) 1 := ⟨by positivity,(div_le_one hn₀).2 hN⟩
  have hb : 0 ≤ 1-p+p/3 := by linarith only [hp.1,hp.2]
  have h : 1-p+p/3 ≤ exp (-(2/3)*p) := by linarith only [Real.add_one_le_exp (-(2/3)*p)]
  have hm := pow_le_pow_left₀ hb h n
  rw [← exp_natCast_mul] at hm
  have hPow : (3:ℝ)^27 ≤ exp 30 := by
    have hh := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤3) exp_ten_ninth_ge_three.le 27
    rwa [← exp_natCast_mul,show ((27:ℕ):ℝ)*(10/9)=30 by norm_num] at hh
  have hProd := mul_le_mul hPow hm (pow_nonneg hb _) (exp_pos 30).le
  rw [← exp_add] at hProd
  change Ranks.chance n (Iio k) p < _
  refine (rank_shortage_weight hk hp).trans_lt (hProd.trans_lt ?_)
  apply exp_lt_exp.mpr
  unfold p
  have hEq : (n:ℝ)*(-(2/3)*(100/(n:ℝ)))=-(200/3) := by field_simp; ring
  rw [hEq]
  norm_num

theorem Gaussian_extreme_exception {n : ℕ} (hn : n ≤ 497000) :
    6*(n:ℝ)*Q 8 < 2/10^9 := by
  have hb := QAt_holds (8*(S:ℤ))
  have he : ((8*(S:ℤ):ℤ):ℝ)/S=8 := by
    push_cast
    exact mul_div_cancel_right₀ _ grid_pos.ne'
  rw [he] at hb
  have hQ : Q 8 ≤ ((QAt (8*(S:ℤ))).hi:ℝ)/S := (le_div_iff₀ grid_pos).2 hb.2
  have hCheck : 6*497000*(QAt (8*(S:ℤ))).hi*10^9 < 2*(S:ℤ) := by decide +kernel
  have hNum : 6*497000*((QAt (8*(S:ℤ))).hi:ℝ)*(10^9:ℝ) < 2*(S:ℝ) := by exact_mod_cast hCheck
  have hRealN : (n:ℝ) ≤ 497000 := by exact_mod_cast hn
  have h1 := mul_le_mul_of_nonneg_right hRealN (Q_pos 8).le
  have h2 := mul_le_mul_of_nonneg_left hQ (show (0:ℝ)≤6*497000 by norm_num)
  have hStrict : (6:ℝ)*497000*(((QuadCheck.QAt (8*(QuadCheck.S:ℤ))).hi:ℝ)/QuadCheck.S) < 2/10^9 := by
    rw [← mul_div_assoc,div_lt_div_iff₀ QuadCheck.grid_pos (by positivity)]
    exact hNum
  linarith only [h1,h2,hStrict]

theorem screen_exception_total :
    (4:ℝ)*(1/10^10+2/10^8+2/10^9+2*exp (-36)) < 1/10^7 := by
  have hTwo : (2:ℝ) ≤ exp 1 := by linarith only [Real.add_one_le_exp (1:ℝ)]
  have hPow := pow_le_pow_left₀ (show (0:ℝ)≤2 by norm_num) hTwo 36
  rw [← exp_natCast_mul,mul_one] at hPow
  have h := inv_anti₀ (by positivity : 0 < (2:ℝ)^36) hPow
  rw [← exp_neg] at h
  norm_num at h ⊢
  linarith only [h]

end ScreenGrid
end
end V8.RealModel