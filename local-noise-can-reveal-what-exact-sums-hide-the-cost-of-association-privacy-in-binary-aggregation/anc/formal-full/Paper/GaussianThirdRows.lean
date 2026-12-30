import Paper.GaussianFirstRows
import Paper.GaussianCubicBalls
import Paper.GaussianMomentParity

set_option autoImplicit false
set_option maxRecDepth 20000
set_option maxHeartbeats 4800000

namespace Paper

open Metric Set
open scoped BigOperators NNReal

def gaussianCubicCenter : Fin 4 → Fin 4 → ℚ :=
  ![![-0.33543829079562104,0.1314545658565613,0.9239760227459318,0.2564608260482015],![-0.05931448713896367,0.2705479882574262,1.2215762680281472,0.5099274981477039],![0.4396383789010398,0.5848791088872465,1.7921790359561793,1.0003949214660948],![1.2817130688450553,1.3047292939717747,2.796007776585385,1.9053557606115632]]

def gaussianCubicDensityCenter : Fin 4 → Fin 4 → ℚ :=
  ![![0.37711769321066474086,0.39551020685062538461,0.26033021958336518194,0.38603601496434052177],![0.39824111625470573868,0.38460569429426484285,0.18917877292340961010,0.35030483028162138011],![0.36219248378572888828,0.33622311077770438554,0.08006700905963050393,0.24187516509083164896],![0.17546200966948575146,0.17031633133277922535,0.00800436487620330199,0.06495056606854250339]]

def gaussianCubicSurvivalCenter : Fin 4 → Fin 4 → ℚ :=
  ![![0.63135275625054085510,0.44770786290107525677,0.17774939983379574035,0.39879751269989463713],![0.52364918881861969286,0.39336935178423402212,0.11093395384242875564,0.30505112817708051135],![0.33009951969083067587,0.27931450333092766378,0.03655214583173232880,0.15855971336741318479],![0.09997165937329084684,0.09599252140976523217,0.00258690777422840792,0.02836692086597501891]]

def gaussianCubicExpCenter : Fin 4 → ℚ :=
  ![2.71828182845904523536,7.38905609893065022723,54.59815003314423907811,2980.95798704172827474359]

def gaussianCubicPreconditioner : Fin 4 → Fin 4 → Fin 4 → ℚ :=
  ![![![-0.838192356783,0.747451551266,-0.821540830312,-0.385290255880],![-0.070202438858,-0.916297211605,-0.388820500487,-0.385290255880],![-0.834777606588,0.291768616238,0.345695226905,-0.385290255880],![-0.657790504326,0.171135046582,-0.237690107384,0.000000000000]],![![-0.603980987836,0.472573490918,-0.348043847570,-0.390501385703],![-0.161926986050,-0.036910557356,-0.248636051856,-0.390501385703],![-0.597032226010,0.170503615994,0.037967099471,-0.390501385703],![-0.498204549364,0.220183360710,-0.153672431227,-0.000000000000]],![![-0.402970525322,0.297086614768,-0.122389740692,-0.406503029247],![-0.267099701280,0.213589308885,-0.112001368334,-0.406503029247],![-0.387365393796,0.144118708832,-0.025648998783,-0.406503029247],![-0.364439887510,0.201544346853,-0.071553447506,-0.000000000000]],![![-0.270429458709,0.148284388471,-0.031517561912,-0.437794154259],![-0.258313358973,0.144369993719,-0.031260423633,-0.437794154259],![-0.246044741937,0.093533847892,-0.014599794824,-0.437794154259],![-0.253397128463,0.114574700278,-0.021286718374,-0.000000000000]]]

def gaussianCubicEvalRadius : ℚ := 1/1000000000000000000

def gaussianCubicExpBall (i : Fin 4) : RationalBall :=
  (gaussianCubicExpCenter i,gaussianCubicEvalRadius)

def gaussianCubicDensityBall (i j : Fin 4) : RationalBall :=
  (gaussianCubicDensityCenter i j,gaussianCubicEvalRadius)

def gaussianCubicSurvivalBall (i j : Fin 4) : RationalBall :=
  (gaussianCubicSurvivalCenter i j,gaussianCubicEvalRadius)

def gaussianCubicCoordinateBall (i j : Fin 4) : RationalBall :=
  (gaussianCubicCenter i j,gaussianCertRadius)

def gaussianCubicDensityBox (i j : Fin 4) : RationalBall :=
  (gaussianCubicDensityCenter i j,gaussianCubicEvalRadius+gaussianCertRadius)

def gaussianCubicSurvivalBox (i j : Fin 4) : RationalBall :=
  (gaussianCubicSurvivalCenter i j,gaussianCubicEvalRadius+gaussianCertRadius)

noncomputable def gaussianCubicRealCenter (i j : Fin 4) : ℝ := gaussianCubicCenter i j
noncomputable def gaussianCubicRealPreconditioner (i j k : Fin 4) : ℝ := gaussianCubicPreconditioner i j k

private theorem gaussianCubicExp_center_error (i : Fin 4) :
    let a := gaussianExpBall (gaussianCertEpsilon i)
    |a.1-gaussianCubicExpCenter i|+a.2 ≤ gaussianCubicEvalRadius := by
  fin_cases i <;> decide +kernel

private theorem gaussianCubicDensity_center_error (i j : Fin 4) :
    let a := gaussianDensityBall (gaussianCubicCenter i j)
    |a.1-gaussianCubicDensityCenter i j|+a.2 ≤ gaussianCubicEvalRadius := by
  fin_cases i <;> fin_cases j <;> decide +kernel

private theorem gaussianCubicSurvival_center_error (i j : Fin 4) :
    let a := gaussianSurvivalBall (gaussianCubicCenter i j)
    |a.1-gaussianCubicSurvivalCenter i j|+a.2 ≤ gaussianCubicEvalRadius := by
  fin_cases i <;> fin_cases j <;> decide +kernel

theorem gaussianCubicExpBall_covers (i : Fin 4) :
    (gaussianCubicExpBall i).Covers (Real.exp (gaussianCertEpsilon i : ℝ)) :=
  RationalBall.covers_of_recenter (gaussianExpBall_covers _ (by fin_cases i <;> decide +kernel))
    (gaussianCubicExp_center_error i)

theorem gaussianCubicDensityBall_covers (i j : Fin 4) :
    (gaussianCubicDensityBall i j).Covers (standardGaussianDensity (gaussianCubicRealCenter i j)) :=
  RationalBall.covers_of_recenter (gaussianDensityBall_covers _ (by fin_cases i <;> fin_cases j <;> decide +kernel))
    (gaussianCubicDensity_center_error i j)

theorem gaussianCubicSurvivalBall_covers (i j : Fin 4) :
    (gaussianCubicSurvivalBall i j).Covers (gaussianSurvival (gaussianCubicRealCenter i j)) :=
  RationalBall.covers_of_recenter (gaussianSurvivalBall_covers _ (by fin_cases i <;> fin_cases j <;> decide +kernel))
    (gaussianCubicSurvival_center_error i j)

private theorem gaussianCubicCoordinateBall_covers {i : Fin 4} {z : Fin 4 → ℝ}
    (hz : z ∈ closedBall (gaussianCubicRealCenter i) (gaussianCertRadius : ℝ)) (j : Fin 4) :
    (gaussianCubicCoordinateBall i j).Covers (z j) := by
  rw [mem_closedBall,dist_eq_norm] at hz
  exact (norm_le_pi_norm (z-gaussianCubicRealCenter i) j).trans hz

private theorem gaussianCubicDensityBox_covers {i : Fin 4} {z : Fin 4 → ℝ}
    (hz : z ∈ closedBall (gaussianCubicRealCenter i) (gaussianCertRadius : ℝ)) (j : Fin 4) :
    (gaussianCubicDensityBox i j).Covers (standardGaussianDensity (z j)) :=
  RationalBall.covers_of_lipschitz lipschitz_standardGaussianDensity
    (gaussianCubicDensityBall i j) (gaussianCubicDensityBall_covers i j)
    (gaussianCubicCoordinateBall_covers hz j)

private theorem gaussianCubicSurvivalBox_covers {i : Fin 4} {z : Fin 4 → ℝ}
    (hz : z ∈ closedBall (gaussianCubicRealCenter i) (gaussianCertRadius : ℝ)) (j : Fin 4) :
    (gaussianCubicSurvivalBox i j).Covers (gaussianSurvival (z j)) :=
  RationalBall.covers_of_lipschitz lipschitz_gaussianSurvival
    (gaussianCubicSurvivalBall i j) (gaussianCubicSurvivalBall_covers i j)
    (gaussianCubicCoordinateBall_covers hz j)

def gaussianCubicCenterResidual (i r : Fin 4) : RationalBall :=
  ∑ j, (RationalBall.point (gaussianCubicPreconditioner i r j)).mul
    (gaussianCubicSystemBall (gaussianCubicExpBall i) (fun k => RationalBall.point (gaussianCubicCenter i k))
      (gaussianCubicDensityBall i) (gaussianCubicSurvivalBall i) j)

def gaussianCubicJacobianResidual (i r s : Fin 4) : RationalBall :=
  (RationalBall.point (if r=s then 1 else 0)).sub
    (∑ j, (RationalBall.point (gaussianCubicPreconditioner i r j)).mul
      (gaussianCubicJacobianBall (gaussianCubicExpBall i) (gaussianCubicCoordinateBall i)
        (gaussianCubicDensityBox i) (gaussianCubicSurvivalBox i) j s))

private theorem gaussianCubicCenterResidual_checked (i r : Fin 4) :
    let a := gaussianCubicCenterResidual i r
    |a.1|+a.2 ≤ 1/10000000000 := by
  fin_cases i <;> fin_cases r <;> decide +kernel

private theorem gaussianCubicJacobianResidual_checked (i r : Fin 4) :
    (∑ s, (|(gaussianCubicJacobianResidual i r s).1|+(gaussianCubicJacobianResidual i r s).2)) ≤ 1/1000 := by
  fin_cases i <;> fin_cases r <;> decide +kernel

private theorem gaussianCubicCenterResidual_bound (i : Fin 4) :
    ‖matrixContinuousLinearMap (gaussianCubicRealPreconditioner i)
      (gaussianCubicSystem (Real.exp (gaussianCertEpsilon i : ℝ)) (gaussianCubicRealCenter i))‖
        ≤ 1/10000000000 := by
  rw [pi_norm_le_iff_of_nonempty]
  intro r
  rw [matrixContinuousLinearMap_apply,Real.norm_eq_abs]
  have h := RationalBall.covers_sum Finset.univ _ _ (fun j _ => RationalBall.covers_mul
    (RationalBall.covers_point (gaussianCubicPreconditioner i r j))
    (gaussianCubicSystemBall_covers (gaussianCubicExpBall_covers i)
      (fun k => RationalBall.covers_point (gaussianCubicCenter i k))
      (gaussianCubicDensityBall_covers i) (gaussianCubicSurvivalBall_covers i) j))
  have hQ : ((|(gaussianCubicCenterResidual i r).1|+(gaussianCubicCenterResidual i r).2 : ℚ) : ℝ) ≤
      ((1/10000000000 : ℚ) : ℝ) :=
    (Rat.cast_le (K := ℝ)).mpr (gaussianCubicCenterResidual_checked i r)
  rw [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] at hQ
  exact (RationalBall.abs_le h).trans hQ

private theorem gaussianCubicJacobianResidual_bound {i : Fin 4} {z : Fin 4 → ℝ}
    (hz : z ∈ closedBall (gaussianCubicRealCenter i) (gaussianCertRadius : ℝ)) (r : Fin 4) :
    (∑ s, |(if r=s then (1 : ℝ) else 0)-∑ j, gaussianCubicRealPreconditioner i r j *
        gaussianCubicJacobian (Real.exp (gaussianCertEpsilon i : ℝ)) z j s|) ≤ 1/1000 := by
  have h (s : Fin 4) : (gaussianCubicJacobianResidual i r s).Covers
      ((if r=s then (1 : ℝ) else 0)-∑ j, gaussianCubicRealPreconditioner i r j *
        gaussianCubicJacobian (Real.exp (gaussianCertEpsilon i : ℝ)) z j s) := by
    have hCover := RationalBall.covers_sub (RationalBall.covers_point (if r=s then 1 else 0))
      (RationalBall.covers_sum Finset.univ _ _ (fun j _ => RationalBall.covers_mul
        (RationalBall.covers_point (gaussianCubicPreconditioner i r j))
        (gaussianCubicJacobianBall_covers (gaussianCubicExpBall_covers i) (gaussianCubicCoordinateBall_covers hz)
          (gaussianCubicDensityBox_covers hz) (gaussianCubicSurvivalBox_covers hz) j s)))
    by_cases hs : r = s
    · simpa only [gaussianCubicJacobianResidual,gaussianCubicRealPreconditioner,ite_eq_left hs,Rat.cast_one] using hCover
    · simpa only [gaussianCubicJacobianResidual,gaussianCubicRealPreconditioner,ite_eq_right hs,Rat.cast_zero] using hCover
  refine (Finset.sum_le_sum (fun s _ => RationalBall.abs_le (h s))).trans ?_
  have hQ := (Rat.cast_le (K := ℝ)).mpr (gaussianCubicJacobianResidual_checked i r)
  push_cast at hQ ⊢
  exact hQ

private theorem gaussianCubicBoxShape {i : Fin 4} {z : Fin 4 → ℝ}
    (hz : z ∈ closedBall (gaussianCubicRealCenter i) (gaussianCertRadius : ℝ)) :
    z 0 < z 1 ∧ z 1 < z 2 ∧ 0 ≤ z 3 ∧ 0 < gaussianCubicDerivativeFloor (z 0) (z 1) (z 2) := by
  let h := gaussianCubicCoordinateBall_covers hz
  refine ⟨RationalBall.less_of_balls (h 0) (h 1) ?_,RationalBall.less_of_balls (h 1) (h 2) ?_,
    (RationalBall.positive (h 3) ?_).le,RationalBall.positive
      (gaussianCubicFloorBall_covers (h 0) (h 1) (h 2)) ?_⟩
  all_goals fin_cases i <;> decide +kernel

theorem gaussianMomentValue_third_mem_certified_box (i : Fin 4) :
    gaussianMomentValue (gaussianCertEpsilon i : ℝ) 3 ∈
      Icc ((gaussianCubicCenter i 3-gaussianCertRadius : ℚ) : ℝ)
        ((gaussianCubicCenter i 3+gaussianCertRadius : ℚ) : ℝ) := by
  have he : 0 < (gaussianCertEpsilon i : ℝ) := by fin_cases i <;> norm_num [gaussianCertEpsilon]
  rw [gaussianMomentValue_eq_capacity he.le]
  push_cast
  refine gaussianMomentCapacity_three_mem_box (Real.one_lt_exp_iff.mpr he) (gaussianCubicRealCenter i)
    (gaussianCubicRealPreconditioner i) (by norm_num [gaussianCertRadius])
    (q := (1/1000 : ℝ≥0)) (by norm_num) (fun _ hz => gaussianCubicJacobianResidual_bound hz) ?_
    (fun _ hz => gaussianCubicBoxShape hz)
  have h := gaussianCubicCenterResidual_bound i
  norm_num [gaussianCertRadius]
  linarith only [h]

end Paper




