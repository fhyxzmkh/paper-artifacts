import StrictContinuity
open Finset
noncomputable section
namespace NNM
inductive Group4 where
 | A0 | A1 | D | U
deriving DecidableEq
open Group4

def baseX : Group4 → ℝ
  | A0 => 1
  | A1 => 60/61
  | D => -1
  | U => 23/265
def baseY : Group4 → ℝ
  | A0 => 0
  | A1 => 11/61
  | D => 0
  | U => 264/265

lemma base_circle (i : Group4) : baseX i ^ 2 + baseY i ^ 2 = 1 := by
  cases i <;> norm_num [baseX,baseY]

def excludes (i : Group4) := if i = D then A0 else D
def chord (i j : Group4) := (baseX i-baseX j)^2+(baseY i-baseY j)^2
def marginSq (z : ℝ) (i j : Group4) :=
  (2501/10000)*chord i j + if (i=U ↔ j=U) then 0 else z

theorem grid_bound (z : ℝ) (lo : 0 ≤ z) (hi : z ≤ 2*(42/100)^2)
    (i j : Group4) :
    marginSq z i j < 1001/1000 ∧ (j ≠ excludes i →
      marginSq z i j + 61/10000 < marginSq z i (excludes i)) := by
  cases i <;> cases j <;> norm_num [marginSq,excludes,chord,baseX,baseY] <;>
    first | linarith | constructor <;> linarith

lemma grid_nuc (i : Group4) (h : i ≠ U) :
    (6/5)^2 < chord i U := by
  cases i <;> norm_num [chord,baseX,baseY] at *
end NNM
