import Basic
import Mathlib.Analysis.Real.Sqrt
open Finset
noncomputable section
namespace NNM

-- Split a prescribed planar resultant into vectors of squared lengths A and B.
theorem plane_split (a b A B : ℝ) (ha : 3/4 ≤ A) (ua : A ≤ 1)
    (hb : 3/4 ≤ B) (ub : B ≤ 1) (h : 3/4 ≤ a^2+b^2) (u : a^2+b^2 ≤ 1) :
    ∃ x y : ℝ, x^2+y^2=A ∧ (a-x)^2+(b-y)^2=B := by
  let C := a^2+b^2
  let d := (C+A-B)/2
  have hc : 3/4 ≤ C := h
  have uc : C ≤ 1 := u
  have pos : 0 < C := by linarith
  have r : 0 ≤ A*C-d^2 := by
    have v : d ≤ 5/8 := by unfold d; linarith
    have w : 0 ≤ d := by unfold d; linarith
    nlinarith [mul_nonneg (sub_nonneg.mpr ha) (sub_nonneg.mpr hc)]
  let e := Real.sqrt (A*C-d^2)
  have ee : e^2 = A*C-d^2 := Real.sq_sqrt r
  let x := (a*d-b*e)/C
  let y := (b*d+a*e)/C
  have de : d^2+e^2 = A*C := by linarith
  have eq : x^2+y^2=A := by
    unfold x y
    field_simp
    calc
      _ = (a^2+b^2)*(d^2+e^2) := by ring
      _ = _ := by rw [de]; unfold C; ring
  have dot : a*x+b*y=d := by
    unfold x y
    field_simp
    unfold C
    ring
  exact ⟨x,y,eq,by unfold d C at dot; linarith⟩
end NNM
