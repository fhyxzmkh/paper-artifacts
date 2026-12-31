import V8Math.BridgeTailSpeed
import V8Math.GaussianScore
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import V8Math.ProjectedGridArithmetic
import V8Math.TailBridge
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import V8Math.QuadSeries
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts


open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel.TailBridge
noncomputable section

/-- The standardized excess moments evaluated in the fixed-design numerical certificate. -/
def projectedTailRecurrence (x : ℝ) : ℕ → ℝ
  | 0 => Q x
  | 1 => phi x-x*Q x
  | n+2 => ((n:ℝ)+1)*projectedTailRecurrence x n-x*projectedTailRecurrence x (n+1)

theorem projected_D_eq_recurrence (b : TailBridge) (j : ℕ) (a : ℝ) :
    b.D j a = b.c*b.h^j*phi b.t*projectedTailRecurrence (b.t-a*b.h) j/phi (b.t-a*b.h) := by
  let l := b.t-a*b.h
  have hphi : phi l ≠ 0 := (phi_pos _).ne'
  have hquot : exp (-(a*b.h)*b.t+(a*b.h)^2/2) = phi b.t/phi l :=
    (eq_div_iff hphi).mpr (b.tilt_pdf a b.t)
  induction j using Nat.twoStepInduction with
  | zero =>
      rw [b.D_zero,hquot,projectedTailRecurrence,pow_zero,mul_one]
      ring
  | one =>
      rw [b.D_first,b.D_zero,hquot,projectedTailRecurrence,pow_one]
      change b.h*(b.c*phi b.t-l*(b.c*(phi b.t/phi l*Q l))) =
        b.c*b.h*phi b.t*(phi l-l*Q l)/phi l
      field_simp [hphi]
  | more n h₀ h₁ =>
      rw [b.D_next,h₀,h₁,projectedTailRecurrence]
      rw [pow_succ _ (n+1),pow_succ _ n]
      field_simp [hphi]

end
end V8.RealModel.TailBridge


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 230000

namespace V8.RealModel
noncomputable section

/-- One-sided central Gaussian moments in the fixed-design prior calculation. -/
def projectedCentralMoment (n : ℕ) (t : ℝ) := ∫ x in (0:ℝ)..t, x^n*phi x

theorem projected_central_zero (t : ℝ) :
    projectedCentralMoment 0 t = 1/2-Q t := by
  have hQ : Q 0 = 1/2 := by
    have h := standardG_tail_symmetry 0
    rw [neg_zero] at h
    linarith
  simp only [projectedCentralMoment,pow_zero,one_mul]
  linarith only [Q_add 0 t,hQ]

theorem projected_central_one (t : ℝ) :
    projectedCentralMoment 1 t = phi 0-phi t := by
  have hc : Continuous (fun x : ℝ => x*phi x) := continuous_id.mul phi_cont
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => dphi x) (hc.neg.intervalIntegrable 0 t)
  rw [intervalIntegral.integral_neg] at h
  simp only [projectedCentralMoment,pow_one]
  linarith only [h]

theorem projected_central_recurrence (n : ℕ) (t : ℝ) :
    projectedCentralMoment (n+2) t = ((n:ℝ)+1)*projectedCentralMoment n t - t^(n+1)*phi t := by
  have hd (x : ℝ) : HasDerivAt (fun u => u^(n+1)*phi u)
      (((n:ℝ)+1)*(x^n*phi x)-x^(n+2)*phi x) x := by
    have h := ((hasDerivAt_id x).pow (n+1)).mul (dphi x)
    convert h using 1
    · rfl
    · simp only [Pi.pow_apply,id_eq,Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,mul_one]
      rw [pow_succ _ (n+1)]
      ring
  have h₀ : Continuous (fun x : ℝ => ((n:ℝ)+1)*(x^n*phi x)) :=
    ((continuous_id.pow n).mul phi_cont).const_mul _
  have h₁ : Continuous (fun x : ℝ => x^(n+2)*phi x) := (continuous_id.pow (n+2)).mul phi_cont
  have h := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ => hd x) ((h₀.sub h₁).intervalIntegrable 0 t)
  rw [intervalIntegral.integral_sub (h₀.intervalIntegrable 0 t) (h₁.intervalIntegrable 0 t),
    intervalIntegral.integral_const_mul,zero_pow (Nat.succ_ne_zero n),zero_mul,sub_zero] at h
  unfold projectedCentralMoment
  linarith only [h]

end
end V8.RealModel


open Real
open scoped Real
set_option autoImplicit false

namespace V8.RealModel.QuadCheck

/-- Repeated squaring with outward rounding at every multiplication. -/
def Box.power (a : Box) (n : ℕ) : Box :=
  if _hz : n = 0 then 1 else
    let r := a.power (n/2)
    if n%2 = 0 then r*r else r*r*a
termination_by n
decreasing_by omega

theorem Box.Holds.power {A : Box} {x : ℝ} (hx : A.Holds x) (n : ℕ) :
    (A.power n).Holds (x^n) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [Box.power]
    split_ifs with hz he
    · subst n
      change (Box.whole (Int.ofNat 1)).Holds (x^0)
      norm_num [Box.Holds,Box.whole,Box.point]
    · have hn : n = n/2*2 := by omega
      have h := ih (n/2) (by omega)
      simpa only [← pow_two,← pow_mul,← hn] using h.mul h
    · have hn : n/2*2+1 = n := by omega
      have h := ih (n/2) (by omega)
      simpa only [← pow_two,← pow_mul,← pow_succ,hn] using (h.mul h).mul hx

def Box.maximum (a b : Box) : Box := ⟨max a.lo b.lo,max a.hi b.hi⟩

theorem Box.Holds.maximum {A B : Box} {x y : ℝ} (h : A.Holds x) (k : B.Holds y) :
    (A.maximum B).Holds (max x y) := by
  have e : max x y*(S:ℝ) = max (x*S) (y*S) := by
    rcases le_total x y with g|g
    · rw [max_eq_right g,max_eq_right (mul_le_mul_of_nonneg_right g grid_pos.le)]
    · rw [max_eq_left g,max_eq_left (mul_le_mul_of_nonneg_right g grid_pos.le)]
  simpa only [Box.Holds, Box.maximum, Int.cast_max, e] using
    And.intro (max_le_max h.1 k.1) (max_le_max h.2 k.2)

end V8.RealModel.QuadCheck


open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 330000

namespace V8.RealModel

noncomputable def projectedFixedPrior (h : ℝ) (hh : 0 < h) : TailBridge :=
  ⟨log 3/(2*h),h,√(3/4)*exp (-h^2/2),
    div_pos (log_pos (by norm_num)) (mul_pos (by norm_num) hh),hh,
    mul_pos (sqrt_pos_of_pos (by norm_num)) (exp_pos _)⟩

theorem projectedFixedPrior_h (h : ℝ) (hh : 0 < h) : (projectedFixedPrior h hh).h = h := rfl

theorem projectedFixedPrior_t (h : ℝ) (hh : 0 < h) :
    (projectedFixedPrior h hh).t = (log 3/2)/h := by unfold projectedFixedPrior; ring

theorem projectedFixedPrior_c (h : ℝ) (hh : 0 < h) :
    (projectedFixedPrior h hh).c = √(3/4)*phi h/phi 0 := by
  rw [phi_eq,phi_eq]
  simp only [zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,exp_zero,mul_one]
  have h0 : √(2*π) ≠ 0 := (sqrt_pos_of_pos (by positivity)).ne'
  unfold projectedFixedPrior
  field_simp

theorem projectedFixedPrior_calibration (h : ℝ) (hh : 0 < h) :
    (projectedFixedPrior h hh).h*(projectedFixedPrior h hh).t = log 3/2 ∧
      (projectedFixedPrior h hh).c = √(3/4)*exp (-(projectedFixedPrior h hh).h^2/2) := by
  refine ⟨?_,rfl⟩
  rw [projectedFixedPrior_h,projectedFixedPrior_t]
  field_simp [hh.ne']

namespace QuadCheck

def logThreeHalfCut : ℕ → Box
  | 0 => 0
  | n+1 => logThreeHalfCut n + frac 1 (2^(2*n+1)*(2*n+1))

noncomputable def logThreeHalfPartial (n : ℕ) : ℝ :=
  ∑ j ∈ Finset.range n, (1/2:ℝ)^(2*j+1)/(2*(j:ℝ)+1)

theorem logThreeHalfCut_holds (n : ℕ) : (logThreeHalfCut n).Holds (logThreeHalfPartial n) := by
  induction n with
  | zero =>
      simp only [logThreeHalfCut,logThreeHalfPartial,Finset.range_zero,Finset.sum_empty]
      change (Box.whole (Int.ofNat 0)).Holds (0:ℝ)
      norm_num [Box.Holds,Box.whole,Box.point]
  | succ n ih =>
      rw [logThreeHalfPartial,Finset.sum_range_succ,← logThreeHalfPartial,logThreeHalfCut]
      apply ih.add
      have h := frac_holds 1 (by positivity : 0 < 2^(2*n+1)*(2*n+1))
      convert h using 1
      push_cast
      rw [div_pow,one_pow,div_div]

/-- 110 positive terms with an outward rounding allowance on the signed grid. -/
def logThreeHalfBox : Box := (logThreeHalfCut 110).widen (10^35)

set_option maxRecDepth 8000 in
theorem logThreeHalfPartial_110_remainder :
    |log 3/2-logThreeHalfPartial 110| < (1:ℝ)/2^219 := by
  have h := Real.sum_range_sub_log_div_le (x := (1/2:ℝ)) (by norm_num) 110
  have he : (1+(1/2:ℝ))/(1-1/2) = 3 := by norm_num
  rw [he,show (1:ℝ)/2*log 3 = log 3/2 by ring] at h
  change |log 3/2-logThreeHalfPartial 110| ≤ _ at h
  apply h.trans_lt
  norm_num

theorem logThreeHalfBox_holds : logThreeHalfBox.Holds (log 3/2) := by
  apply (logThreeHalfCut_holds 110).widen
  have h := Real.sum_range_sub_log_div_le (x := (1/2:ℝ)) (by norm_num) 110
  have he : (1+(1/2:ℝ))/(1-1/2) = 3 := by norm_num
  rw [he,show (1:ℝ)/2*log 3 = log 3/2 by ring] at h
  change |log 3/2-logThreeHalfPartial 110| ≤ _
  apply h.trans
  norm_num [S]

def fixedPriorCutoff (h : Box) : Box := logThreeHalfBox.div h
def fixedPriorWeight (h : Box) : Box := ((frac 3 4).sqrt*pdf h).div (pdf 0)

theorem fixedPriorCutoff_holds {H : Box} {h : ℝ} (hh : 0 < h)
    (hH : H.Holds h) (hLo : 0 < H.lo) : (fixedPriorCutoff H).Holds (projectedFixedPrior h hh).t := by
  rw [projectedFixedPrior_t]
  exact logThreeHalfBox_holds.div hH hLo

theorem fixedPriorWeight_holds {H : Box} {h : ℝ} (hh : 0 < h)
    (hH : H.Holds h) (hLo : 0 < (pdf 0).lo) : (fixedPriorWeight H).Holds (projectedFixedPrior h hh).c := by
  rw [projectedFixedPrior_c]
  have hz : (0:Box).Holds 0 := by
    change (Box.whole (Int.ofNat 0)).Holds (0:ℝ)
    norm_num [Box.Holds,Box.whole,Box.point]
  have hfrac : (frac 3 4).Holds (3/4:ℝ) := by
    simpa only [Int.cast_ofNat,Nat.cast_ofNat] using frac_holds 3 (by decide : 0 < 4)
  exact ((hfrac.sqrt (by norm_num)).mul hH.pdf).div hz.pdf hLo

end QuadCheck
end V8.RealModel


open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option maxRecDepth 8000

namespace V8.RealModel.QuadCheck
noncomputable section

theorem projected_exp_cut_nonneg {u : ℝ} (hu : 0 ≤ u) (n : ℕ) :
    0 ≤ exp u-expCut n u := by
  have h : HasSum (fun i => mon u (i+n)) (exp u-expCut n u) :=
    (hasSum_nat_add_iff (f := mon u) n).mpr (by
      change HasSum _ (exp u-expCut n u+expCut n u)
      rw [sub_add_cancel]
      exact mon_sum u)
  rw [← h.tsum_eq]
  exact tsum_nonneg fun i => div_nonneg (pow_nonneg hu _) (Nat.cast_nonneg _)

theorem projected_exp_cut_upper {u : ℝ} (hu : 0 ≤ u) (hU : u ≤ 10) :
    exp u-expCut 73 u ≤ 2*(10:ℝ)^73/(Nat.factorial 73:ℝ) := by
  have hCond : ‖(u:ℂ)‖/(Nat.succ 73:ℝ) ≤ 1/2 := by
    rw [Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg hu]
    norm_num
    linarith only [hU]
  have h := Complex.exp_bound' (n := 73) hCond
  have he : Complex.exp (u:ℂ)-(∑ j ∈ Finset.range 73, (u:ℂ)^j/(Nat.factorial j:ℂ)) =
      ((exp u-expCut 73 u:ℝ):ℂ) := by
    simp only [expCut,Complex.ofReal_sub,Complex.ofReal_exp,Complex.ofReal_sum,
      Complex.ofReal_div,Complex.ofReal_pow,Complex.ofReal_natCast]
  rw [he,Complex.norm_real,Complex.norm_real,Real.norm_eq_abs,Real.norm_eq_abs,abs_of_nonneg hu,
    abs_of_nonneg (projected_exp_cut_nonneg hu 73)] at h
  exact h.trans ((mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu hU _) (Nat.cast_nonneg _))
      (by norm_num)).trans_eq (by ring))

/-- The ninth-degree alternating Taylor polynomial is a lower bound for exp(-Z). -/
theorem projected_exp_neg_lower {z : ℝ} (hz : 0 ≤ z) (hZ : z ≤ 11) :
    expCut 10 (-z) ≤ exp (-z) := by
  have he : HasSum (fun i => mon (-z) (i+10)) (exp (-z)-expCut 10 (-z)) :=
    (hasSum_nat_add_iff (f := mon (-z)) 10).mpr (by
      change HasSum _ (exp (-z)-expCut 10 (-z)+expCut 10 (-z))
      rw [sub_add_cancel]
      exact mon_sum _)
  have hSign (j : ℕ) : mon (-z) (j+10) = (-1:ℝ)^j*mon z (j+10) := by
    rw [mon,mon,neg_pow z,pow_add (-1:ℝ)]
    norm_num
    ring
  simp_rw [hSign] at he
  have h := (mon_decreasing hz (n := 10) (by exact_mod_cast hZ)).alternating_series_le_tendsto
    he.tendsto_sum_nat 0
  simpa only [mul_zero,Finset.range_zero,Finset.sum_empty,sub_nonneg] using h

def projectedInverseGaussianApprox (x : ℝ) :=
  (x/phi 0)*∑ j ∈ Finset.range 73, (x^2/2)^j/((Nat.factorial j:ℝ)*(2*(j:ℝ)+1))

private theorem projected_exp_cut_integral (x : ℝ) :
    (∫ u in (0:ℝ)..x, expCut 73 (u^2/2)) =
      x*∑ j ∈ Finset.range 73, (x^2/2)^j/((Nat.factorial j:ℝ)*(2*(j:ℝ)+1)) := by
  unfold expCut
  rw [intervalIntegral.integral_finsetSum,Finset.mul_sum]
  · apply Finset.sum_congr rfl
    intro j _
    have he (u : ℝ) : (u^2/2)^j/(Nat.factorial j:ℝ) = (1/((2:ℝ)^j*Nat.factorial j))*u^(2*j) := by
      rw [div_pow,pow_mul]
      ring
    simp_rw [he,intervalIntegral.integral_const_mul,integral_pow]
    rw [zero_pow (Nat.succ_ne_zero _),sub_zero,pow_succ,div_pow,pow_mul]
    push_cast
    have hF : (Nat.factorial j:ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos j).ne'
    have hJ : 2*(j:ℝ)+1 ≠ 0 := (by positivity : 0 < 2*(j:ℝ)+1).ne'
    field_simp [hF,hJ]
  · intro j _
    exact (((continuous_id.pow 2).div_const 2).pow j |>.div_const _).intervalIntegrable 0 x

private theorem projected_phi_zero_lower : (1:ℝ)/3 < phi 0 := by
  rw [phi_eq,show -(0:ℝ)^2/2 = 0 by norm_num,exp_zero,mul_one]
  have h : √(2*π) < 3 := (sqrt_lt' (by norm_num)).mpr (by linarith only [Real.pi_lt_four])
  simpa only [one_div] using one_div_lt_one_div_of_lt (sqrt_pos_of_pos (by positivity)) h

theorem projected_inverse_gauss_approx_strict {x : ℝ} (hx : 0 ≤ x) (hX : x^2/2 ≤ 10) :
    projectedInverseGaussianApprox x ≤ ∫ u in (0:ℝ)..x, (phi u)⁻¹ ∧
      (∫ u in (0:ℝ)..x, (phi u)⁻¹) < projectedInverseGaussianApprox x+1/10^28 := by
  let N := 2*(10:ℝ)^73/(Nat.factorial 73:ℝ)
  have mC : Continuous (fun u : ℝ => expCut 73 (u^2/2)) := by
    unfold expCut
    fun_prop
  have mE : Continuous (fun u : ℝ => exp (u^2/2)) := by fun_prop
  have mN : Continuous (fun u : ℝ => expCut 73 (u^2/2)+N) := mC.add continuous_const
  have hU (u : ℝ) (hu : u ∈ Icc (0:ℝ) x) : u^2/2 ≤ 10 :=
    (div_le_div_of_nonneg_right (pow_le_pow_left₀ hu.1 hu.2 2) (by norm_num)).trans hX
  have hP (u : ℝ) : 0 ≤ u^2/2 := by positivity
  have hlo := intervalIntegral.integral_mono_on (μ := volume) hx (mC.intervalIntegrable _ _) (mE.intervalIntegrable _ _)
    (fun u _ => sub_nonneg.mp (projected_exp_cut_nonneg (hP u) 73))
  have hhi := intervalIntegral.integral_mono_on (μ := volume) hx (mE.intervalIntegrable _ _) (mN.intervalIntegrable _ _)
    (fun u hu => by linarith only [projected_exp_cut_upper (hP u) (hU u hu)])
  rw [intervalIntegral.integral_add (mC.intervalIntegrable _ _) intervalIntegrable_const,
    intervalIntegral.integral_const,smul_eq_mul,sub_zero] at hhi
  have hK (u : ℝ) : (phi u)⁻¹ = (phi 0)⁻¹*exp (u^2/2) := by
    rw [phi_eq,phi_eq,mul_inv,← exp_neg]
    simp only [zero_pow (by decide : (2:ℕ) ≠ 0),neg_zero,zero_div,exp_zero,mul_one,neg_div,neg_neg]
  have hInvert : (∫ u in (0:ℝ)..x, (phi u)⁻¹) =
      (phi 0)⁻¹*(∫ u in (0:ℝ)..x, exp (u^2/2)) := by
    calc
      _ = ∫ u in (0:ℝ)..x, (phi 0)⁻¹*exp (u^2/2) := intervalIntegral.integral_congr fun u _ => hK u
      _ = _ := intervalIntegral.integral_const_mul _ _
  rw [hInvert]
  have hp := phi_pos 0
  have he : (phi 0)⁻¹*(∫ u in (0:ℝ)..x, expCut 73 (u^2/2)) = projectedInverseGaussianApprox x := by
    rw [projected_exp_cut_integral,projectedInverseGaussianApprox]
    ring
  constructor
  · rw [← he]
    exact mul_le_mul_of_nonneg_left hlo (inv_nonneg.mpr hp.le)
  · have hX₅ : x ≤ 5 := by nlinarith only [sq_nonneg (x-5),hX]
    have hP₃ : (phi 0)⁻¹ ≤ 3 := by
      have h := one_div_le_one_div_of_le (by norm_num : 0 < (1:ℝ)/3) projected_phi_zero_lower.le
      simpa only [one_div,inv_inv] using h
    have hN : 0 ≤ N := by unfold N; positivity
    have hErr : (phi 0)⁻¹*(x*N) < 1/10^28 := by
      have hM := mul_le_mul hP₃ (mul_le_mul_of_nonneg_right hX₅ hN) (mul_nonneg hx hN)
        (by norm_num : 0 ≤ (3:ℝ))
      have hInteger : 30 * 10 ^ 101 < Nat.factorial 73 := by decide +kernel
      have hReal : (30:ℝ) * 10 ^ 101 < (Nat.factorial 73:ℝ) := by exact_mod_cast hInteger
      have hFactorial : 0 < (Nat.factorial 73:ℝ) := by exact_mod_cast Nat.factorial_pos 73
      refine hM.trans_lt ?_
      calc
        (3:ℝ)*(5*N) = (30 * 10 ^ 73) / (Nat.factorial 73:ℝ) := by unfold N; ring
        _ < 1/10^28 := (div_lt_div_iff₀ hFactorial (by positivity)).2 (by
          rw [one_mul,mul_assoc,← pow_add]
          exact hReal)
    have h := mul_le_mul_of_nonneg_left hhi (inv_nonneg.mpr hp.le)
    rw [mul_add,he] at h
    calc
      (phi 0)⁻¹*(∫ u in (0:ℝ)..x, exp (u^2/2)) ≤
          projectedInverseGaussianApprox x + (phi 0)⁻¹*(x*N) := h
      _ < projectedInverseGaussianApprox x+1/10^28 := add_lt_add_of_le_of_lt le_rfl hErr

theorem projected_inverse_gauss_approx {x : ℝ} (hx : 0 ≤ x) (hX : x^2/2 ≤ 10) :
    projectedInverseGaussianApprox x ≤ ∫ u in (0:ℝ)..x, (phi u)⁻¹ ∧
      (∫ u in (0:ℝ)..x, (phi u)⁻¹) ≤ projectedInverseGaussianApprox x+1/10^28 := by
  obtain ⟨h₀,h₁⟩ := projected_inverse_gauss_approx_strict hx hX
  exact ⟨h₀,h₁.le⟩

end
end V8.RealModel.QuadCheck


open Real
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.QuadCheck

/-- The interval recurrence for the excess moments R_j evaluated at the tilted Gaussian cutoff. -/
def fixedTailMoment (l : Box) : ℕ → Box
  | 0 => tail l
  | 1 => pdf l-l*tail l
  | j+2 => Box.whole (j+1)*fixedTailMoment l j-l*fixedTailMoment l (j+1)

theorem fixedTailMoment_holds {l : Box} {x : ℝ} (hx : l.Holds x) (n : ℕ) :
    (fixedTailMoment l n).Holds (TailBridge.projectedTailRecurrence x n) := by
  induction n using Nat.twoStepInduction with
  | zero => exact hx.tail
  | one => exact hx.pdf.sub (hx.mul hx.tail)
  | more j h₀ h₁ =>
      simp only [fixedTailMoment,TailBridge.projectedTailRecurrence]
      have hj : (Box.whole (j+1)).Holds ((j:ℝ)+1) := by
        simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one] using whole_holds ((j:ℤ)+1)
      exact (hj.mul h₀).sub (hx.mul h₁)

def fixedTiltMoment (h t c a : Box) (j : ℕ) : Box :=
  let l := t-a*h
  (c*h.power j*pdf t*fixedTailMoment l j).div (pdf l)

theorem fixedTiltMoment_holds {b : TailBridge} {h t c a : Box} {u : ℝ}
    (hh : h.Holds b.h) (ht : t.Holds b.t) (hc : c.Holds b.c) (ha : a.Holds u)
    (hlo : 0 < (pdf (t-a*h)).lo) (j : ℕ) : (fixedTiltMoment h t c a j).Holds (b.D j u) := by
  rw [b.projected_D_eq_recurrence]
  have hl := ht.sub (ha.mul hh)
  exact (((hc.mul (hh.power j)).mul ht.pdf).mul (fixedTailMoment_holds hl j)).div hl.pdf hlo

/-- The interval recurrence for ordinary Gaussian moments on the central half interval. -/
def fixedCentralMoment (t : Box) : ℕ → Box
  | 0 => frac 1 2-tail t
  | 1 => pdf 0-pdf t
  | j+2 => Box.whole (j+1)*fixedCentralMoment t j-t.power (j+1)*pdf t

private theorem zero_holds : (0:Box).Holds 0 := by
  change (Box.whole (Int.ofNat 0)).Holds (0:ℝ)
  norm_num [Box.Holds,Box.whole,Box.point]

theorem fixedCentralMoment_holds {t : Box} {x : ℝ} (ht : t.Holds x) (n : ℕ) :
    (fixedCentralMoment t n).Holds (projectedCentralMoment n x) := by
  induction n using Nat.twoStepInduction with
  | zero =>
      rw [projected_central_zero]
      exact (frac_holds 1 (by decide : 0 < 2)).sub ht.tail
  | one =>
      rw [projected_central_one]
      exact zero_holds.pdf.sub ht.pdf
  | more j h₀ _ =>
      rw [projected_central_recurrence]
      have hj : (Box.whole (j+1)).Holds ((j:ℝ)+1) := by
        simpa only [Int.cast_natCast,Int.cast_add,Int.cast_one] using whole_holds ((j:ℤ)+1)
      exact (hj.mul h₀).sub ((ht.power (j+1)).mul ht.pdf)

def fixedTentMoment (t c : Box) (j : ℕ) : Box :=
  2*c*(fixedCentralMoment t j-(fixedCentralMoment t (j+1)).div t)

def fixedTentSquare (t c : Box) : Box :=
  2*c*(fixedCentralMoment t 2-(2*fixedCentralMoment t 3).div t+
    (fixedCentralMoment t 4).div (t.power 2))

end V8.RealModel.QuadCheck

