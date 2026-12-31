import V8Math.QuadConstants

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace QuadCheck

/-- Positive and negative accumulators keep every operation in natural numbers. -/
def horner (k X : ℕ) : ℕ → ℕ × ℕ
  | 0 => (0,0)
  | n+1 =>
    let z := horner k X n
    let M := 2*S*S*(401-n)
    (S/(k*(400-n)+1)+X*z.2/M, X*z.1/M)

def ungrid (p : ℕ × ℕ) : ℝ := ((p.1:ℝ)-p.2)/S
def arg (x : ℕ) : ℝ := -((x:ℝ)/S)^2/2
def term (k i : ℕ) := 1/((k:ℝ)*i+1)

theorem floor_nat {a b : ℕ} (hb : 0 < b) :
    (↑(a/b):ℝ) ≤ (a:ℝ)/b ∧ (a:ℝ)/b < (↑(a/b):ℝ)+1 := by
  have hp : (0:ℝ) < b := by exact_mod_cast hb
  rw [le_div_iff₀ hp,div_lt_iff₀ hp]
  constructor
  · exact_mod_cast Nat.div_mul_le_self a b
  exact_mod_cast (Nat.div_lt_iff_lt_mul hb).mp (Nat.lt_succ_self (a/b))

theorem round_pair (a b c d e : ℕ) (hb : 0 < b) (he : 0 < e) :
    |ungrid (a/b+c/e,d/e)-((a:ℝ)/b+ (c:ℝ)/e-(d:ℝ)/e)/S| ≤ 2/S := by
  rw [ungrid,← sub_div,abs_div,abs_of_pos grid_pos]
  simp only [Nat.cast_add]
  apply div_le_div_of_nonneg_right _ grid_pos.le
  obtain ⟨hl,hu⟩ := floor_nat (a := a) hb
  obtain ⟨hl',hu'⟩ := floor_nat (a := c) he
  obtain ⟨hl'',hu''⟩ := floor_nat (a := d) he
  rw [abs_le];constructor <;> linarith

theorem horner_step (k x n i : ℕ) (hi : n+i = 400) :
    |ungrid (horner k (x^2) (n+1)) -
      (term k i + arg x/(i+1:ℝ)*ungrid (horner k (x^2) n))| ≤ 2/S := by
  have hs := grid_pos
  have he : 400-n = i := by omega
  have hf : 401-n = i+1 := by omega
  rw [horner,he,hf]
  let z := horner k (x^2) n
  have h := round_pair S (k*i+1) (x^2*z.2) (x^2*z.1) (2*S*S*(i+1))
    (by omega) (by have := S_pos; positivity)
  have hh : term k i + arg x/(i+1:ℝ)*ungrid z =
      ((S:ℝ)/(↑(k*i+1):ℝ)+(↑(x^2*z.2):ℝ)/(↑(2*S*S*(i+1)):ℝ)-
        (↑(x^2*z.1):ℝ)/(↑(2*S*S*(i+1)):ℝ))/S := by
    unfold term arg ungrid
    push_cast
    field_simp
    ring
  rw [hh];exact h

end QuadCheck

end
end V8.RealModel
