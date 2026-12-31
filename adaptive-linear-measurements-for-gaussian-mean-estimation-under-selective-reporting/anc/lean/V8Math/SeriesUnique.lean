import V8Math.GaussianSeries

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- A coefficient comparison argument that uses just convergence on (0,1]. -/
theorem series_zero_first {c : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → HasSum (fun n => c n * t^n) 0) : c 0 = 0 := by
  have hs : Summable (fun n => ‖c (n+1)‖) := by
    have hh : Summable c := by simpa using (h 1 zero_lt_one le_rfl).summable
    exact ((summable_nat_add_iff 1).mpr hh).norm
  let A := ∑' n, ‖c (n+1)‖
  have ha : 0 ≤ A := tsum_nonneg (fun _ => norm_nonneg _)
  by_contra hn
  have hc := norm_pos_iff.mpr hn
  let t := ‖c 0‖ / (‖c 0‖+A)
  have ht : 0 < t := by unfold t; positivity
  have hu : t ≤ 1 := (div_le_one (by positivity : 0 < ‖c 0‖+A)).mpr (by linarith)
  have hr : HasSum (fun n => c (n+1)*t^(n+1)) (-c 0) := by
    simpa using (hasSum_nat_add_iff' 1).mpr (h t ht hu)
  have hb (n : ℕ) : ‖c (n+1)*t^(n+1)‖ ≤ ‖c (n+1)‖ * t := by
    rw [norm_mul,Real.norm_of_nonneg (by positivity : 0 ≤ t^(n+1)),pow_succ]
    exact mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left ht.le (pow_le_one₀ ht.le hu)) (norm_nonneg _)
  have hm := (norm_tsum_le_tsum_norm hr.summable.norm).trans
    (hr.summable.norm.tsum_le_tsum hb (hs.mul_right t))
  rw [hr.tsum_eq,norm_neg,tsum_mul_right] at hm
  change ‖c 0‖ ≤ A*(‖c 0‖/(‖c 0‖+A)) at hm
  rw [← mul_div_assoc,le_div_iff₀ (by positivity)] at hm
  nlinarith

theorem series_zero_all {c : ℕ → ℝ}
    (h : ∀ t : ℝ, 0 < t → t ≤ 1 → HasSum (fun n => c n * t^n) 0) :
    ∀ n, c n = 0 := by
  intro n
  induction n generalizing c with
  | zero => exact series_zero_first h
  | succ n ih =>
    apply ih (c := fun k => c (k+1))
    intro t ht hu
    have h0 := series_zero_first h
    have hh := ((hasSum_nat_add_iff' 1).mpr (h t ht hu)).div_const t
    simp only [Finset.sum_range_one,h0,zero_mul,sub_zero,zero_div] at hh
    apply hh.congr_fun
    intro j
    rw [pow_succ,← mul_assoc,mul_div_cancel_right₀ _ ht.ne']

theorem tiltSeries_unique {a b : ℕ → ℝ} {g : ℝ → ℝ}
    (ha : ∀ t, HasSum (fun n => a n * tiltSeriesTerm t n) (g t))
    (hb : ∀ t, HasSum (fun n => b n * tiltSeriesTerm t n) (g t)) : a = b := by
  have hz : ∀ n, (a n-b n)/√(n.factorial:ℝ) = 0 := by
    apply series_zero_all (c := fun n => (a n-b n)/√(n.factorial:ℝ))
    intro t _ _
    have hs := (ha t).sub (hb t)
    rw [sub_self] at hs
    apply hs.congr_fun
    intro j
    simp only [tiltSeriesTerm]
    ring
  funext n
  exact sub_eq_zero.mp ((div_eq_zero_iff.mp (hz n)).resolve_right (by positivity))

theorem gaussianSeries_zero (f : Lp ℝ 2 standardG) :
    gaussianSeries f 0 = ∫ y, f y ∂standardG := by
  have hs := gaussianSeries_transform f 0
  have he : HasSum (fun n => gaussianSeries f n * tiltSeriesTerm 0 n) (gaussianSeries f 0) := by
    have h := hasSum_single (f := fun n => gaussianSeries f n * tiltSeriesTerm 0 n) 0
      (fun n hn => by simp [tiltSeriesTerm,zero_pow hn])
    simpa [tiltSeriesTerm] using h
  simpa [shiftLikelihood] using he.unique hs

end
end V8.RealModel
