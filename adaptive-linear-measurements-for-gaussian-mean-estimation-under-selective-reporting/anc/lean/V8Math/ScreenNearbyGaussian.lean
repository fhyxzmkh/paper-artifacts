import V8Math.ScreenGridGaussianFast

open MeasureTheory Set Real
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace V8.RealModel
noncomputable section
namespace QuadCheck

private def nearbyExp (a x : ℝ) :=
  let t := a*x+x^2/2
  1-t+t^2/2-t^3/6

def nearbyMassRatio (a x : ℝ) :=
  x-a*x^2/2+(a^2-1)*x^3/6+(3*a-a^3)*x^4/24+
    (1-2*a^2)*x^5/40-a*x^6/48-x^7/336

private theorem nearbyExp_approx {a x : ℝ} (ha : a ∈ Icc 0 9) (hx : x ∈ Icc 0 (1/100)) :
    |exp (-(a*x+x^2/2))-nearbyExp a x| ≤ (1:ℝ)/240000 := by
  let t := a*x+x^2/2
  have ht : 0 ≤ t := by dsimp [t]; have := ha.1; have := hx.1; positivity
  have ht' : t ≤ (1:ℝ)/10 := by
    have h₁ := mul_le_mul ha.2 hx.2 hx.1 (by norm_num : (0:ℝ) ≤ 9)
    have h₂ := pow_le_pow_left₀ hx.1 hx.2 2
    dsimp only [t]
    linarith only [h₁,h₂]
  have h := mon_remainder (n:=4) ht (ht'.trans (by norm_num))
  have hRepr : expCut 4 (-t) = nearbyExp a x := by
    unfold nearbyExp expCut t
    norm_num [Finset.sum_range_succ,Nat.factorial]
    ring
  rw [hRepr] at h
  apply h.trans
  unfold mon
  norm_num [Nat.factorial]
  nlinarith only [pow_le_pow_left₀ ht ht' 4]

private theorem nearbyMassRatio_deriv (a x : ℝ) : HasDerivAt (nearbyMassRatio a) (nearbyExp a x) x := by
  unfold nearbyMassRatio nearbyExp
  convert (((((((hasDerivAt_id x).sub (((hasDerivAt_id x).pow 2).const_mul a |>.div_const 2)).add
    (((hasDerivAt_id x).pow 3).const_mul (a^2-1) |>.div_const 6)).add
    (((hasDerivAt_id x).pow 4).const_mul (3*a-a^3) |>.div_const 24)).add
    (((hasDerivAt_id x).pow 5).const_mul (1-2*a^2) |>.div_const 40)).sub
    (((hasDerivAt_id x).pow 6).const_mul a |>.div_const 48)).sub
    (((hasDerivAt_id x).pow 7).div_const 336)) using 1
  · funext y
    simp only [Pi.add_apply,Pi.sub_apply,Pi.pow_apply,id_eq]
  · norm_num [id_eq]
    ring

theorem nearby_Q_error {a d : ℝ} (ha : a ∈ Icc 0 9) (hd : d ∈ Icc 0 (1/100)) :
    |Q (a+d)-(Q a-phi a*nearbyMassRatio a d)| ≤ phi a*(d/240000) := by
  let f := fun x : ℝ => exp (-(a*x+x^2/2))
  let g := nearbyExp a
  have hF : Continuous f := by dsimp [f]; fun_prop
  have hG : Continuous g := by
    change Continuous (fun x : ℝ => 1-(a*x+x^2/2)+(a*x+x^2/2)^2/2-(a*x+x^2/2)^3/6)
    fun_prop
  have hD : (∫ x in (0:ℝ)..d,g x) = nearbyMassRatio a d := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ => nearbyMassRatio_deriv a x)
      (hG.intervalIntegrable _ _)]
    simp [nearbyMassRatio]
  have hE : |(∫ x in (0:ℝ)..d, f x)-nearbyMassRatio a d| ≤ d/240000 := by
    rw [← hD,← intervalIntegral.integral_sub (hF.intervalIntegrable _ _) (hG.intervalIntegrable _ _),
      ← Real.norm_eq_abs]
    have he (x : ℝ) (hx : x ∈ uIoc 0 d) : ‖f x-g x‖ ≤ 1/240000 := by
      rw [uIoc_of_le hd.1] at hx
      rw [Real.norm_eq_abs]
      exact nearbyExp_approx ha ⟨hx.1.le,hx.2.trans hd.2⟩
    simpa only [sub_zero,abs_of_nonneg hd.1,div_eq_mul_inv,mul_comm,one_mul] using
      intervalIntegral.norm_integral_le_of_norm_le_const he
  have hPhi (x : ℝ) : phi (x+a) = phi a*f x := by
    rw [phi_eq,phi_eq,show -(x+a)^2/2 = -a^2/2 + (-(a*x+x^2/2)) by ring,exp_add]
    exact (mul_assoc _ _ _).symm
  have hQ := Q_add a (a+d)
  have hI : (∫ x in a..a+d,phi x) = phi a*(∫ x in (0:ℝ)..d,f x) := by
    have h := intervalIntegral.integral_comp_add_right (a:=0) (b:=d) phi a
    rw [zero_add,add_comm d a] at h
    rw [← h]
    simp_rw [hPhi,intervalIntegral.integral_const_mul]
  rw [hI] at hQ
  have hRepr : Q (a+d)-(Q a-phi a*nearbyMassRatio a d) =
      -(phi a*((∫ x in (0:ℝ)..d,f x)-nearbyMassRatio a d)) := by linarith only [hQ]
  rw [hRepr,abs_neg,abs_mul,abs_of_nonneg (phi_pos a).le]
  exact mul_le_mul_of_nonneg_left hE (phi_pos a).le

end QuadCheck
end
end V8.RealModel