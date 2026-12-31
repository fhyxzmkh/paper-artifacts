import V8Math.TreeBudgetScale
import V8Math.ScaleTails
import V8Math.RankEntropy

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 360000

namespace V8.RealModel
noncomputable section
namespace Search

def treeBaseTail (t : ℝ) : ℝ := t-1-3/t

theorem right_hit_probability {μ ε y : ℝ} {P : Measure ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1)
    (he : ε ∈ Icc (0:ℝ) (1/2)) (hp : InBand μ ε P) :
    (1-ε)*Q (y+1) ≤ P.real (Ioi y) ∧ P.real (Ioi y) ≤ (3/2)*Q (y-1) := by
  have h := band_event he.2 hp (measurableSet_Ioi (a:=y))
  rw [real_tail] at h
  have hlu : y-μ ≤ y+1 := by linarith only [hμ.1]
  have hul : y-1 ≤ y-μ := by linarith only [hμ.2]
  exact ⟨(mul_le_mul_of_nonneg_left (Q_anti.antitone hlu) (by linarith [he.2])).trans h.1,
    h.2.trans ((mul_le_mul_of_nonneg_left (Q_anti.antitone hul) (by linarith [he.1])).trans
      (mul_le_mul_of_nonneg_right (by linarith [he.2]) (Q_pos _).le))⟩

theorem left_hit_probability {μ ε y : ℝ} {P : Measure ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1)
    (he : ε ∈ Icc (0:ℝ) (1/2)) (hp : InBand μ ε P) :
    (1-ε)*Q (y+1) ≤ P.real (Iio (-y)) ∧ P.real (Iio (-y)) ≤ (3/2)*Q (y-1) := by
  have h := right_hit_probability (μ := -μ) (y := y)
    ⟨by linarith only [hμ.2],by linarith only [hμ.1]⟩ he hp.reflect
  have hset : (fun x : ℝ => -x) ⁻¹' Ioi y = Iio (-y) := by
    ext x
    simp only [mem_preimage,mem_Ioi,mem_Iio,lt_neg]
  have hm : Measurable (fun x : ℝ => -x) := measurable_neg
  rw [Measure.real_def,Measure.map_apply hm measurableSet_Ioi,hset] at h
  exact h

theorem rare_hit_polynomial {ε μ t y : ℝ} {b : ℕ} {P : Measure ℝ}
    (he : ε ∈ Icc (0:ℝ) (1/2)) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (hp : InBand μ ε P) (ht : 128 ≤ t) (hy : treeBaseTail t ≤ y) (hb : (b:ℝ) ≤ t^2) :
    (b:ℝ)^13*P.real (Ioi y) ≤ ((3/2)*(Nat.factorial 15:ℝ)*8^15)/t^4 ∧
      (b:ℝ)^13*P.real (Iio (-y)) ≤ ((3/2)*(Nat.factorial 15:ℝ)*8^15)/t^4 := by
  have ht0 : 0 < t := by linarith
  have hthird : 3/t ≤ 1 := (div_le_one ht0).mpr (by linarith)
  have hY : t/2 ≤ y-1 := by dsimp [treeBaseTail] at hy; linarith
  have hq := normal_exp_upper (show 1 ≤ t/2 by linarith)
  have heq : -((t/2)^2)/2 = -(t^2/8) := by ring
  rw [heq] at hq
  have he0 := Real.pow_div_factorial_le_exp (t^2/8) (by positivity) 15
  have hExp : exp (-(t^2/8)) ≤ (Nat.factorial 15:ℝ)*8^15/t^30 := by
    rw [exp_neg,← one_div]
    calc
      _ ≤ 1/((t^2/8)^15/(Nat.factorial 15:ℝ)) :=
        one_div_le_one_div_of_le (by positivity) he0
      _ = _ := by norm_num [div_pow,← pow_mul,div_div]
  have hb' : (b:ℝ)^13 ≤ t^26 :=
    (pow_le_pow_left₀ (Nat.cast_nonneg b) hb 13).trans_eq (by ring)
  have h p (hp0 : 0 ≤ p) (hh : p ≤ (3/2)*Q (y-1)) :
      (b:ℝ)^13*p ≤ ((3/2)*(Nat.factorial 15:ℝ)*8^15)/t^4 := by
    calc
      _ ≤ t^26*p := mul_le_mul_of_nonneg_right hb' hp0
      _ ≤ t^26*((3/2)*Q (t/2)) := mul_le_mul_of_nonneg_left
        (hh.trans (mul_le_mul_of_nonneg_left (Q_anti.antitone hY) (by norm_num))) (by positivity)
      _ ≤ t^26*((3/2)*((Nat.factorial 15:ℝ)*8^15/t^30)) := by gcongr; exact hq.trans hExp
      _ = _ := by field_simp
  exact ⟨h _ measureReal_nonneg (right_hit_probability hμ he hp).2,
    h _ measureReal_nonneg (left_hit_probability hμ he hp).2⟩

end Search
end
end V8.RealModel

