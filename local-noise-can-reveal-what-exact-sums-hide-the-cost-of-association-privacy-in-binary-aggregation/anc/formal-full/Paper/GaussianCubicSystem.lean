import Paper.GaussianCubicCertificate
import Paper.GaussianSurvivalCalculus
import Paper.MatrixSupNorm
import Paper.RootBoxCertificate

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paper

open Metric Polynomial Set
open scoped Polynomial NNReal BigOperators

noncomputable def gaussianCubicSystem (R : ℝ) (z : Fin 4 → ℝ) (i : Fin 4) : ℝ :=
  if i.val < 3 then gaussianCubicMoment R (z 0) (z 1) (z 2) i.val
    -z 3^(i.val+1)*gaussianCubicMass R (z 0) (z 1) (z 2)
  else gaussianCubicShift (z 0) (z 1) (z 2) (z 3)

noncomputable def gaussianCubicJacobian (R : ℝ) (z : Fin 4 → ℝ) (i j : Fin 4) : ℝ :=
  if i.val < 3 then
    if j.val < 3 then
      (R-1)*(if j = 1 then -1 else 1)*standardGaussianDensity (z j)*
        (z 3^(i.val+1)-(realHermitePolynomial (i.val+1)).eval (z j))
    else -(i.val+1 : ℝ)*z 3^i.val*gaussianCubicMass R (z 0) (z 1) (z 2)
  else
    let a := z 3-z 0
    let b := z 3-z 1
    let d := z 3-z 2
    if j = 0 then -1-b*d else if j = 1 then -1-a*d else if j = 2 then -1-a*b
    else 3+b*d+a*d+a*b

private noncomputable def cubicProj (i : Fin 4) : (Fin 4 → ℝ) →L[ℝ] ℝ :=
  ContinuousLinearMap.proj i

private theorem coord_hasFDerivAt (i : Fin 4) (z : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ => x i) (cubicProj i) z :=
  (cubicProj i).hasFDerivAt

private theorem signed_three_hasFDerivAt (f f' : ℝ → ℝ) (z : Fin 4 → ℝ)
    (h : ∀ x, HasDerivAt f (f' x) x) :
    HasFDerivAt (fun x : Fin 4 → ℝ => f (x 0)-f (x 1)+f (x 2))
      (f' (z 0) • cubicProj 0-f' (z 1) • cubicProj 1+
        f' (z 2) • cubicProj 2) z := by
  have hcoord (i : Fin 4) :
      HasFDerivAt (fun x : Fin 4 → ℝ => f (x i)) (f' (z i) • cubicProj i) z := by
    convert (h (z i)).comp_hasFDerivAt z (coord_hasFDerivAt i z) using 1
    ext v
    rfl
  exact ((hcoord 0).sub (hcoord 1)).add (hcoord 2)

private theorem gaussianCubicMass_hasFDerivAt (R : ℝ) (z : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ => gaussianCubicMass R (x 0) (x 1) (x 2))
      ((R-1) • (-standardGaussianDensity (z 0) • cubicProj 0
        -(-standardGaussianDensity (z 1) • cubicProj 1)
        +(-standardGaussianDensity (z 2) • cubicProj 2))) z := by
  exact ((signed_three_hasFDerivAt gaussianSurvival (fun x => -standardGaussianDensity x) z
    hasDerivAt_gaussianSurvival).const_mul (R-1)).const_add 1

private theorem gaussianCubicMoment_hasFDerivAt (R : ℝ) (j : ℕ) (z : Fin 4 → ℝ) :
    HasFDerivAt (fun x : Fin 4 → ℝ => gaussianCubicMoment R (x 0) (x 1) (x 2) j)
      ((R-1) • (-(standardGaussianDensity (z 0)*(realHermitePolynomial (j+1)).eval (z 0)) •
        cubicProj 0
        -(-(standardGaussianDensity (z 1)*(realHermitePolynomial (j+1)).eval (z 1)) •
          cubicProj 1)
        +(-(standardGaussianDensity (z 2)*(realHermitePolynomial (j+1)).eval (z 2)) •
          cubicProj 2))) z := by
  exact (signed_three_hasFDerivAt
    (fun x => standardGaussianDensity x*(realHermitePolynomial j).eval x)
    (fun x => -(standardGaussianDensity x*(realHermitePolynomial (j+1)).eval x)) z
    (hasDerivAt_standardGaussianDensity_mul_hermite j)).const_mul (R-1)

theorem gaussianCubicSystem_hasFDerivAt (R : ℝ) (z : Fin 4 → ℝ) :
    HasFDerivAt (gaussianCubicSystem R)
      (matrixContinuousLinearMap (gaussianCubicJacobian R z)) z := by
  rw [matrixContinuousLinearMap,hasFDerivAt_pi]
  intro i
  by_cases hi : i.val < 3
  · simp only [gaussianCubicSystem,ite_eq_left hi]
    have hM := gaussianCubicMoment_hasFDerivAt R i.val z
    have hL := gaussianCubicMass_hasFDerivAt R z
    have hF := hM.sub (((coord_hasFDerivAt 3 z).pow (i.val+1)).mul hL)
    convert hF using 1
    ext v
    simp only [rowContinuousLinearMap_apply,gaussianCubicJacobian,ite_eq_left hi,Fin.sum_univ_four,
      sub_apply,add_apply,smul_apply,
      cubicProj,ContinuousLinearMap.proj_apply,smul_eq_mul]
    norm_num
    ring
  · simp only [gaussianCubicSystem,ite_eq_right hi,gaussianCubicShift]
    have ha := (coord_hasFDerivAt 3 z).sub (coord_hasFDerivAt 0 z)
    have hb := (coord_hasFDerivAt 3 z).sub (coord_hasFDerivAt 1 z)
    have hd := (coord_hasFDerivAt 3 z).sub (coord_hasFDerivAt 2 z)
    have hF := ((ha.mul hb).mul hd).add ((ha.add hb).add hd)
    convert hF using 1
    ext v
    simp only [rowContinuousLinearMap_apply,gaussianCubicJacobian,ite_eq_right hi,Fin.sum_univ_four,
      sub_apply,add_apply,smul_apply,
      cubicProj,ContinuousLinearMap.proj_apply,smul_eq_mul]
    norm_num
    ring

theorem gaussianMomentCapacity_three_of_system_zero {R : ℝ} (hR : 1 < R) {z : Fin 4 → ℝ}
    (hab : z 0 < z 1) (hbd : z 1 < z 2) (hm : 0 ≤ z 3)
    (hfloor : 0 < gaussianCubicDerivativeFloor (z 0) (z 1) (z 2))
    (hzero : gaussianCubicSystem R z = 0) : gaussianMomentCapacity 3 R = z 3 := by
  apply gaussianMomentCapacity_three_of_root hR hab hbd hm ?_ ?_ hfloor
  · intro j
    let i := Fin.castLE (by decide : 3 ≤ 4) j
    have he := congrFun hzero i
    have hi : i.val < 3 := j.isLt
    simp only [gaussianCubicSystem,ite_eq_left hi,Pi.zero_apply,sub_eq_zero] at he
    exact he
  · have he := congrFun hzero (3 : Fin 4)
    simpa [gaussianCubicSystem] using he

theorem gaussianMomentCapacity_three_mem_box {R : ℝ} (hR : 1 < R) (z₀ : Fin 4 → ℝ)
    (B : Fin 4 → Fin 4 → ℝ) {a : ℝ} (ha : 0 ≤ a) {q : ℝ≥0} (hq : q < 1)
    (hJ : ∀ z ∈ closedBall z₀ a, ∀ i, ∑ j, |(if i=j then (1 : ℝ) else 0)-
      ∑ k, B i k*gaussianCubicJacobian R z k j| ≤ (q : ℝ))
    (hres : ‖matrixContinuousLinearMap B (gaussianCubicSystem R z₀)‖+(q : ℝ)*a ≤ a)
    (hshape : ∀ z ∈ closedBall z₀ a, z 0 < z 1 ∧ z 1 < z 2 ∧ 0 ≤ z 3 ∧
      0 < gaussianCubicDerivativeFloor (z 0) (z 1) (z 2)) :
    gaussianMomentCapacity 3 R ∈ Icc (z₀ 3-a) (z₀ 3+a) := by
  classical
  have hJ' (z) (hz : z ∈ closedBall z₀ a) :
      ‖ContinuousLinearMap.id ℝ _-(matrixContinuousLinearMap B).comp
        (matrixContinuousLinearMap (gaussianCubicJacobian R z))‖₊ ≤ q := by
    rw [id_sub_matrixContinuousLinearMap_comp]
    exact matrixContinuousLinearMap_nnNorm_le _ (hJ z hz)
  obtain ⟨z,⟨hz,hzero⟩,_⟩ := existsUnique_zero_of_root_box (gaussianCubicSystem R)
    (fun z => matrixContinuousLinearMap (gaussianCubicJacobian R z))
    (matrixContinuousLinearMap B) z₀ ha hq (fun z _ => gaussianCubicSystem_hasFDerivAt R z) hJ' hres
  obtain ⟨hab,hbd,hm,hfloor⟩ := hshape z hz
  rw [gaussianMomentCapacity_three_of_system_zero hR hab hbd hm hfloor hzero]
  have hcoord : |z 3-z₀ 3| ≤ a :=
    (norm_le_pi_norm (z-z₀) 3).trans (by simpa only [mem_closedBall,dist_eq_norm] using hz)
  obtain ⟨hl,hu⟩ := abs_le.mp hcoord
  exact ⟨by linarith only [hl],by linarith only [hu]⟩

end Paper

