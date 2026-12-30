import Bias
import Paper.Decision
set_option autoImplicit false
set_option maxHeartbeats 1900000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

def V (Q : Channel T) (x : Paper.Matrix n T) (j : Fin T) :=
  expect Q x (fun k => (statistic F j k - expect Q x (statistic F j))^2)

theorem mse (Q : Channel T) (x : Paper.Matrix n T) (j : Fin T) :
    4 * loss Q x j (decoder F p n j) =
      ((85/100)*p.a * expect Q x (statistic F j) - (2*fractionPos x j-1))^2 +
      ((85/100)*p.a)^2 * V F Q x j := by
  let c := (85/100)*p.a
  let r := 2*fractionPos x j-1
  let m := expect Q x (statistic F j)
  have eq (k : Counts n T) :
      4 * (releaseMass Q x k * (decoder F p n j k - fractionPos x j)^2) =
      (c*m-r)^2 * releaseMass Q x k +
      (2*c*(c*m-r)) * (releaseMass Q x k * statistic F j k - m * releaseMass Q x k) +
      c^2 * (releaseMass Q x k * (statistic F j k - m)^2) := by
    unfold c r decoder
    ring
  change 4 * (∑ k, releaseMass Q x k * (decoder F p n j k - fractionPos x j)^2) = _
  rw [Finset.mul_sum]
  simp only [eq,Finset.sum_add_distrib,← Finset.mul_sum,Finset.sum_sub_distrib,releaseMass_sum,
    mul_one]
  unfold V c r m expect
  ring

lemma scalar_bound (a f θ e v : ℝ) (ha : 0 < a) (hh : a ≤ 1/5)
    (fl : 999/100000 ≤ f) (fh : f ≤ 1001/100000)
    (htheta : |θ| ≤ 1) (he : |e| ≤ 2/125 * a^2 * f^2)
    (hv : v ≤ 109/10000) :
    ((85/100)*a*((931/1000)*a*f*θ+e)-θ)^2 + ((85/100)*a)^2*v ≤
      1-79/10000*a^2 := by
  have hf : 0 ≤ f := by linarith
  have ea : |e| ≤ (1/2000000)*a := by
    refine he.trans ?_
    have g := pow_le_pow_left₀ hf fh 2
    nlinarith only [mul_le_mul_of_nonneg_left g (sq_nonneg a),
      mul_le_mul_of_nonneg_left hh ha.le, ha]
  have h2 : a^2 ≤ 1/25 := by nlinarith
  have low : 0 ≤ 1-(85/100)*(931/1000)*a^2*f := by
    nlinarith only [mul_le_mul h2 fh hf (by norm_num)]
  have b : |(85/100)*a*((931/1000)*a*f*θ+e)-θ| ≤ 1 - 79/10000*a^2 := by
    rw [show (85/100)*a*((931/1000)*a*f*θ+e)-θ =
       -((1-(85/100)*(931/1000)*a^2*f)*θ)+(85/100)*a*e by ring]
    refine (abs_add_le _ _).trans ?_
    rw [abs_neg,abs_mul,abs_mul,abs_of_nonneg low,abs_of_pos (show 0<85/100*a by positivity)]
    nlinarith only [mul_le_mul_of_nonneg_left htheta low,
      mul_le_mul_of_nonneg_left ea ha.le, mul_le_mul_of_nonneg_left fl (sq_nonneg a),sq_nonneg a]
  have hb := pow_le_pow_left₀ (abs_nonneg _) b 2
  rw [sq_abs] at hb
  nlinarith only [hb,mul_le_mul_of_nonneg_left hv (sq_nonneg a),
    mul_le_mul_of_nonneg_left h2 (sq_nonneg a),sq_nonneg a]

theorem risk_of_variance (hn : 0 < n)
    (fl : 999/100000 ≤ (n:ℝ)/T) (fh : (n:ℝ)/T ≤ 1001/100000)
    (hv : ∀ j x, V F (channel F p ht) (n:=n) x j ≤ 109/10000) :
    4 * jointRisk n (channel F p ht) ≤ 1-79/10000*p.a^2 := by
  let _ : Nonempty (Fin T) := ⟨⟨0,ht⟩⟩
  let Q := channel F p ht
  have hn' : (n:ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have ht' : (T:ℝ) ≠ 0 := by exact_mod_cast ht.ne'
  rw [mul_comm,← le_div_iff₀ (by norm_num : (0:ℝ)<4)]
  refine (ciInf_le (worstLoss_range_bddBelow Q (id : JointDecoder n T → JointDecoder n T))
    (decoder F p n)).trans ?_
  apply worstLoss_le
  intro j x
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm,id_eq,mse]
  let θ := 2*fractionPos x j-1
  let e := expect Q x (statistic F j) - ((931/1000)*p.a/T) * ∑ i, sign (x i j)
  have hθ : |θ| ≤ 1 := by
    unfold θ
    rw [abs_le]
    constructor <;> linarith [fractionPos_nonneg x j,fractionPos_le_one x j]
  have h : expect Q x (statistic F j) = (931/1000)*p.a*((n:ℝ)/T)*θ+e := by
    have g := congrFun (observed_eq x) j
    simp only [observed,counts_val,signs] at g
    unfold e θ fractionPos
    rw [← g]
    field_simp
    ring
  rw [h]
  exact scalar_bound _ _ _ _ _ p.pos p.small fl fh hθ (bias_bound F p ht x j) (hv j x)

#print axioms risk_of_variance
end Sprint
