import V8Math.BitLastStep

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

def steps (x y δ : ℝ) : ℕ := ⌊(y-x)/δ⌋₊

theorem step_count {x y δ : ℝ} (hd : 0 < δ) (hg : δ ≤ y-x) :
    1 ≤ (steps x y δ:ℝ) ∧
    δ ≤ (y-x)/(steps x y δ:ℝ) ∧ (y-x)/(steps x y δ:ℝ) ≤ 2*δ ∧
    y-x < ((steps x y δ:ℝ)+1)*δ := by
  have h : 1 ≤ (y-x)/δ := (one_le_div hd).mpr hg
  have h₀ : (1:ℕ) ≤ steps x y δ := Nat.le_floor (by simpa using h)
  have hp : 1 ≤ (steps x y δ:ℝ) := by exact_mod_cast h₀
  have hn : 0 < (steps x y δ:ℝ) := by linarith
  have hl := (le_div_iff₀ hd).mp (Nat.floor_le (zero_le_one.trans h))
  have hu : y-x < ((steps x y δ:ℝ)+1)*δ :=
    (div_lt_iff₀ hd).mp (Nat.lt_floor_add_one _)
  change (steps x y δ:ℝ)*δ ≤ y-x at hl
  refine ⟨hp,(le_div_iff₀ hn).mpr (by linarith),(div_le_iff₀ hn).mpr ?_,hu⟩
  linarith [mul_le_mul_of_nonneg_right hp hd.le]

def Growth (q : ℝ → ℝ) (δ e : ℝ) :=
  ∀ x ∈ Icc (-1:ℝ) 1, ∀ y ∈ Icc (-1:ℝ) 1, y-x ∈ Icc δ (2*δ) →
    3*q x-4*e < q y

variable {q : ℝ → ℝ} {δ e x y : ℝ}

theorem Growth.iterate (h : Growth q δ e) (hd : 0 < δ) (hg : δ ≤ y-x)
    (hx : -1 ≤ x) (hy : y ≤ 1) :
    3^(steps x y δ)*(q x-2*e) ≤ q y-2*e := by
  let n := steps x y δ
  let d := (y-x)/(n:ℝ)
  obtain ⟨hn,hl,hu,_⟩ := step_count hd hg
  have hp : (n:ℝ) ≠ 0 := by unfold n;linarith
  have he : x+n*d = y := by rw [show (n:ℝ)*d = y-x from mul_div_cancel₀ _ hp];ring
  have hz : 0 ≤ d := hd.le.trans hl
  have hm (i : ℕ) (hi : i ≤ n) : x+i*d ∈ Icc (-1:ℝ) 1 := by
    refine ⟨hx.trans (le_add_of_nonneg_right (by positivity)),?_⟩
    have hh := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hi : (i:ℝ) ≤ n) hz
    linarith
  have hi (i : ℕ) (hik : i ≤ n) : 3^i*(q x-2*e) ≤ q (x+i*d)-2*e := by
    induction i with
    | zero => simp
    | succ i ih =>
      have hj := h _ (hm i (by omega)) _ (hm (i+1) hik)
        (by rw [Nat.cast_add,Nat.cast_one,show x+((i:ℝ)+1)*d-(x+i*d) = d by ring];exact ⟨hl,hu⟩)
      rw [pow_succ]
      linarith only [hj,ih (by omega)]
  have hh := hi n le_rfl
  rwa [he] at hh

theorem last_steps {L B : ℝ} (hB : 0 < B) (hd : 0 < δ)
    (hδ : 1/L ≤ δ) (hb : δ*B = Real.log 3) (hx : x = -1+3/L) (hg : δ ≤ 1-δ-x) :
    2*B-6*Real.log 3 ≤ (steps x (1-δ) δ:ℝ)*Real.log 3 := by
  have hh := (step_count hd hg).2.2.2
  have hs : 3/L ≤ 3*δ := by rw [show 3/L = 3*(1/L) by ring];linarith
  rw [← hb]
  have ht : 2-6*δ ≤ (steps x (1-δ) δ:ℝ)*δ := by linarith
  linarith only [mul_le_mul_of_nonneg_right ht hB.le]

end PrivateBit

end
end V8.RealModel
