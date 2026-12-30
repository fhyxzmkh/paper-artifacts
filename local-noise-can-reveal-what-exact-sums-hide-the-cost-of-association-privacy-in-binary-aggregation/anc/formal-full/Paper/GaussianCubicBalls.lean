import Paper.GaussianCubicSystem
import Paper.RationalBall
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.IntervalCases

set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace Paper

open scoped Polynomial BigOperators

namespace RationalBall

theorem covers_of_recenter {A : RationalBall} {x : ℝ} {c r : ℚ} (h : A.Covers x)
    (hr : |A.1-c|+A.2 ≤ r) : Covers (c,r) x := by
  change |x-(c : ℝ)| ≤ (r : ℝ)
  have hc : |(A.1 : ℝ)-(c : ℝ)|+(A.2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  rw [show x-(c : ℝ) = (x-(A.1 : ℝ))+((A.1 : ℝ)-(c : ℝ)) by ring]
  have h' : |x-(A.1 : ℝ)| ≤ (A.2 : ℝ) := h
  exact (abs_add_le _ _).trans ((add_le_add_left h' _).trans (by rw [add_comm]; exact hc))

theorem less_of_balls {A B : RationalBall} {x y : ℝ} (hx : A.Covers x) (hy : B.Covers y)
    (h : A.1+A.2 < B.1-B.2) : x < y := by
  have h₁ := (_root_.abs_le.mp (show |x-(A.1 : ℝ)| ≤ (A.2 : ℝ) from hx)).2
  have h₂ := (_root_.abs_le.mp (show |y-(B.1 : ℝ)| ≤ (B.2 : ℝ) from hy)).1
  have hc : (A.1 : ℝ)+(A.2 : ℝ) < (B.1 : ℝ)-(B.2 : ℝ) := by exact_mod_cast h
  linarith only [h₁,h₂,hc]

end RationalBall

open RationalBall (point)

def gaussianHermiteBall (j : ℕ) (A : RationalBall) : RationalBall :=
  if j=0 then point 1 else if j=1 then A else if j=2 then (A.pow 2).sub (point 1)
  else (A.pow 3).sub ((point 3).mul A)

theorem gaussianHermiteBall_covers {j : ℕ} (hj : j ≤ 3) {A : RationalBall} {x : ℝ}
    (h : A.Covers x) :
    (gaussianHermiteBall j A).Covers ((realHermitePolynomial j).eval x) := by
  interval_cases j
  · simpa [gaussianHermiteBall,realHermitePolynomial_zero] using RationalBall.covers_point 1
  · simpa [gaussianHermiteBall,realHermitePolynomial_one] using h
  · simpa [gaussianHermiteBall,realHermitePolynomial_two] using
      RationalBall.covers_sub (RationalBall.covers_pow h 2) (RationalBall.covers_point 1)
  · simpa [gaussianHermiteBall,realHermitePolynomial_three] using
      RationalBall.covers_sub (RationalBall.covers_pow h 3)
        (RationalBall.covers_mul (RationalBall.covers_point 3) h)

def gaussianSignedBalls (h : Fin 4 → RationalBall) : RationalBall :=
  (h 0).sub (h 1)+h 2

theorem gaussianSignedBalls_covers {h : Fin 4 → RationalBall} {f : Fin 4 → ℝ}
    (hf : ∀ i, (h i).Covers (f i)) :
    (gaussianSignedBalls h).Covers (f 0-f 1+f 2) :=
  RationalBall.covers_add (RationalBall.covers_sub (hf 0) (hf 1)) (hf 2)

def gaussianMassBall (R : RationalBall) (S : Fin 4 → RationalBall) : RationalBall :=
  point 1+((R.sub (point 1)).mul (gaussianSignedBalls S))

theorem gaussianMassBall_covers {A : RationalBall} {R : ℝ} (hR : A.Covers R)
    {S : Fin 4 → RationalBall} {z : Fin 4 → ℝ} (hS : ∀ i, (S i).Covers (gaussianSurvival (z i))) :
    (gaussianMassBall A S).Covers (gaussianCubicMass R (z 0) (z 1) (z 2)) := by
  simpa only [gaussianMassBall,gaussianCubicMass,Rat.cast_one] using
    RationalBall.covers_add (RationalBall.covers_point 1)
      (RationalBall.covers_mul (RationalBall.covers_sub hR (RationalBall.covers_point 1))
        (gaussianSignedBalls_covers hS))

def gaussianCubicSystemBall (R : RationalBall) (z φ S : Fin 4 → RationalBall) (i : Fin 4) :
    RationalBall :=
  if i.val < 3 then
    ((R.sub (point 1)).mul (gaussianSignedBalls fun j => (φ j).mul (gaussianHermiteBall i.val (z j)))).sub
      (((z 3).pow (i.val+1)).mul (gaussianMassBall R S))
  else
    let a := (z 3).sub (z 0)
    let b := (z 3).sub (z 1)
    let d := (z 3).sub (z 2)
    (a.mul b).mul d+(a+b+d)

theorem gaussianCubicSystemBall_covers {A : RationalBall} {R : ℝ} (hR : A.Covers R)
    {c φ S : Fin 4 → RationalBall} {z : Fin 4 → ℝ}
    (hc : ∀ j, (c j).Covers (z j))
    (hφ : ∀ j, (φ j).Covers (standardGaussianDensity (z j)))
    (hS : ∀ j, (S j).Covers (gaussianSurvival (z j))) (i : Fin 4) :
    (gaussianCubicSystemBall A c φ S i).Covers (gaussianCubicSystem R z i) := by
  by_cases hi : i.val < 3
  · have hH (j : Fin 4) := RationalBall.covers_mul (hφ j)
      (gaussianHermiteBall_covers (j := i.val) (by omega) (hc j))
    have hh := RationalBall.covers_sub
      (RationalBall.covers_mul (RationalBall.covers_sub hR (RationalBall.covers_point 1))
        (gaussianSignedBalls_covers hH))
      (RationalBall.covers_mul (RationalBall.covers_pow (hc 3) (i.val+1)) (gaussianMassBall_covers hR hS))
    simpa only [gaussianCubicSystemBall,gaussianCubicSystem,ite_eq_left hi,gaussianCubicMoment,Rat.cast_one] using hh
  · have ha := RationalBall.covers_sub (hc 3) (hc 0)
    have hb := RationalBall.covers_sub (hc 3) (hc 1)
    have hd := RationalBall.covers_sub (hc 3) (hc 2)
    simpa only [gaussianCubicSystemBall,gaussianCubicSystem,ite_eq_right hi,gaussianCubicShift] using
      RationalBall.covers_add (RationalBall.covers_mul (RationalBall.covers_mul ha hb) hd)
        (RationalBall.covers_add (RationalBall.covers_add ha hb) hd)

def gaussianCubicJacobianBall (R : RationalBall) (z φ S : Fin 4 → RationalBall) (i j : Fin 4) :
    RationalBall :=
  if i.val < 3 then
    if j.val < 3 then
      (((R.sub (point 1)).mul (point (if j=1 then -1 else 1))).mul (φ j)).mul
        (((z 3).pow (i.val+1)).sub (gaussianHermiteBall (i.val+1) (z j)))
    else ((point (-(i.val+1 : ℚ))).mul ((z 3).pow i.val)).mul (gaussianMassBall R S)
  else
    let a := (z 3).sub (z 0)
    let b := (z 3).sub (z 1)
    let d := (z 3).sub (z 2)
    if j=0 then (point (-1)).sub (b.mul d)
    else if j=1 then (point (-1)).sub (a.mul d)
    else if j=2 then (point (-1)).sub (a.mul b)
    else point 3+b.mul d+a.mul d+a.mul b

theorem gaussianCubicJacobianBall_covers {A : RationalBall} {R : ℝ} (hR : A.Covers R)
    {c φ S : Fin 4 → RationalBall} {z : Fin 4 → ℝ}
    (hc : ∀ j, (c j).Covers (z j))
    (hφ : ∀ j, (φ j).Covers (standardGaussianDensity (z j)))
    (hS : ∀ j, (S j).Covers (gaussianSurvival (z j))) (i j : Fin 4) :
    (gaussianCubicJacobianBall A c φ S i j).Covers (gaussianCubicJacobian R z i j) := by
  unfold gaussianCubicJacobianBall gaussianCubicJacobian
  by_cases hi : i.val < 3
  · simp only [ite_eq_left hi]
    by_cases hj : j.val < 3
    · simp only [ite_eq_left hj]
      have h := RationalBall.covers_mul (RationalBall.covers_mul
        (RationalBall.covers_mul (RationalBall.covers_sub hR (RationalBall.covers_point 1))
        (RationalBall.covers_point (if j=1 then -1 else 1))) (hφ j))
        (RationalBall.covers_sub (RationalBall.covers_pow (hc 3) (i.val+1))
          (gaussianHermiteBall_covers (j := i.val+1) (by omega) (hc j)))
      by_cases hj₁ : j = 1
      · simpa only [ite_eq_left hj₁,Rat.cast_neg,Rat.cast_one] using h
      · simpa only [ite_eq_right hj₁,Rat.cast_one] using h
    · simp only [ite_eq_right hj]
      have h := RationalBall.covers_mul
        (RationalBall.covers_mul (RationalBall.covers_point (-(i.val+1 : ℚ)))
          (RationalBall.covers_pow (hc 3) i.val)) (gaussianMassBall_covers hR hS)
      push_cast at h
      exact h
  · simp only [ite_eq_right hi]
    split_ifs with h0 h1 h2
    · simpa only [Rat.cast_neg,Rat.cast_one] using RationalBall.covers_sub (RationalBall.covers_point (-1))
        (RationalBall.covers_mul (RationalBall.covers_sub (hc 3) (hc 1)) (RationalBall.covers_sub (hc 3) (hc 2)))
    · simpa only [Rat.cast_neg,Rat.cast_one] using RationalBall.covers_sub (RationalBall.covers_point (-1))
        (RationalBall.covers_mul (RationalBall.covers_sub (hc 3) (hc 0)) (RationalBall.covers_sub (hc 3) (hc 2)))
    · simpa only [Rat.cast_neg,Rat.cast_one] using RationalBall.covers_sub (RationalBall.covers_point (-1))
        (RationalBall.covers_mul (RationalBall.covers_sub (hc 3) (hc 0)) (RationalBall.covers_sub (hc 3) (hc 1)))
    · have ha := RationalBall.covers_sub (hc 3) (hc 0)
      have hb := RationalBall.covers_sub (hc 3) (hc 1)
      have hd := RationalBall.covers_sub (hc 3) (hc 2)
      simpa only [Rat.cast_ofNat] using RationalBall.covers_add
        (RationalBall.covers_add (RationalBall.covers_add (RationalBall.covers_point 3)
          (RationalBall.covers_mul hb hd)) (RationalBall.covers_mul ha hd))
        (RationalBall.covers_mul ha hb)

def gaussianCubicFloorBall (a b d : RationalBall) : RationalBall :=
  (point 3+a.mul b+b.mul d+d.mul a).sub (((a+b+d).pow 2).mul (point (1/3)))

theorem gaussianCubicFloorBall_covers {A B D : RationalBall} {a b d : ℝ}
    (ha : A.Covers a) (hb : B.Covers b) (hd : D.Covers d) :
    (gaussianCubicFloorBall A B D).Covers (gaussianCubicDerivativeFloor a b d) := by
  have h₁ := RationalBall.covers_add
    (RationalBall.covers_add (RationalBall.covers_add (RationalBall.covers_point 3)
      (RationalBall.covers_mul ha hb)) (RationalBall.covers_mul hb hd)) (RationalBall.covers_mul hd ha)
  have h₂ := RationalBall.covers_mul (RationalBall.covers_pow (RationalBall.covers_add
    (RationalBall.covers_add ha hb) hd) 2) (RationalBall.covers_point (1/3))
  have h := RationalBall.covers_sub h₁ h₂
  simpa only [gaussianCubicFloorBall,gaussianCubicDerivativeFloor,Rat.cast_ofNat,Rat.cast_div,
    Rat.cast_one,div_eq_mul_inv,one_mul,Rat.cast_inv] using h

end Paper

