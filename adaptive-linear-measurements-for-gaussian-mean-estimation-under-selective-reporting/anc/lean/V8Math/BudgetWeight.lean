import V8Math.PaperAdaptive

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def effective (N m l : ℕ) (B : ℝ) := min (N:ℝ) (m*roundWeight l B)

theorem roundWeight_quadratic (l : ℕ) {B : ℝ} (hb : 2 ≤ B) (x : ℝ) :
    roundWeight l (2+|x|) ≤ 2*roundWeight l B*(1+x^2/B^2) := by
  have h : 1 ≤ B := by linarith
  have hp := zero_lt_one.trans_le (roundWeight_one l h)
  rcases le_total (2+|x|) B with hx|hx
  · apply (roundWeight_mono l (by linarith [abs_nonneg x] : 1 ≤ 2+|x|) hx).trans
    have hu : 0 ≤ x^2/B^2 := by positivity
    nlinarith
  · have hd := zero_lt_one.trans_le (depthAt_one l h)
    have hu := depthAt_mono l h hx
    have hr := zero_lt_one.trans_le h
    unfold roundWeight
    apply (div_le_div_of_nonneg_left (sq_nonneg _) hd hu).trans
    field_simp
    nlinarith [sq_abs x,sq_nonneg (|x|-2)]

theorem charge_moment {P : Measure ℝ} {f h : ℝ → ℝ} (hi : Integrable h P)
    (hh : ∀ x, 0 ≤ h x) (hu : ∀ x, f x ≤ h x) (n : ℕ) :
    n*(∫⁻ x, ENNReal.ofReal (f x) ∂P) ≤ ENNReal.ofReal (n * ∫ x, h x ∂P) := by
  rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (n:ℝ)),ENNReal.ofReal_natCast,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ hh)]
  exact mul_le_mul_of_nonneg_left (lintegral_mono fun x => ENNReal.ofReal_le_ofReal (hu x)) bot_le

theorem adaptiveCost_majorant {n N l : ℕ} {v : NNReal} {g h : ℝ → ℝ} {s B : ℝ}
    (hb : 2 ≤ B) (hi : Integrable h (gaussianReal 0 v))
    (hh : ∀ x, g x^2*(1+x^2/B^2) ≤ h x) :
    adaptiveCost n N l v s g ≤ ENNReal.ofReal
      (1229000/s^2 * effective N n l B * (∫ x, h x ∂gaussianReal 0 v)) := by
  have hw := zero_lt_one.trans_le (roundWeight_one l (show 1 ≤ B by linarith))
  have hn (x : ℝ) : g x^2 ≤ h x := by
    refine le_trans ?_ (hh x)
    nlinarith [mul_nonneg (sq_nonneg (g x)) (show 0 ≤ x^2/B^2 by positivity)]
  have hp (x : ℝ) := (sq_nonneg _).trans (hn x)
  have hd (x : ℝ) : weightedSquare l g x ≤ 2*roundWeight l B*h x := by
    unfold weightedSquare
    apply (mul_le_mul_of_nonneg_left (roundWeight_quadratic l hb x) (sq_nonneg _)).trans
    exact (show _ = 2*roundWeight l B*(g x^2*(1+x^2/B^2)) by ring).trans_le
      (mul_le_mul_of_nonneg_left (hh x) (by positivity))
  have hs := charge_moment hi hp hn N
  have hu := charge_moment (hi.const_mul (2*roundWeight l B))
    (fun x => mul_nonneg (by positivity) (hp x)) hd n
  have hj := integral_nonneg (μ := gaussianReal 0 v) hp
  rw [integral_const_mul] at hu
  unfold adaptiveCost effective
  rcases le_total (N:ℝ) (n*roundWeight l B) with he|he
  · rw [min_eq_left he]
    apply (mul_le_mul_of_nonneg_left ((min_le_left _ _).trans hs) (by exact bot_le)).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    apply ENNReal.ofReal_le_ofReal
    have h0 : 0 ≤ 614500/s^2*(N*(∫ x, h x ∂gaussianReal 0 v)) := by positivity
    exact (le_add_of_nonneg_right h0).trans_eq (by ring)
  · rw [min_eq_right he]
    apply (mul_le_mul_of_nonneg_left ((min_le_right _ _).trans hu) (by exact bot_le)).trans
    rw [← ENNReal.ofReal_mul (by positivity)]
    exact le_of_eq (congrArg ENNReal.ofReal (by ring))

end
end V8.RealModel
