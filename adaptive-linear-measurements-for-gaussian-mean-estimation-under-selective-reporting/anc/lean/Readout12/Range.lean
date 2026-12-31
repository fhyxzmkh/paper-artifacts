import Readout12.Averages

open Real
set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option maxRecDepth 8192

namespace V8.RealModel.Readout12
noncomputable section

theorem rounded_weight_bounds {w W : Fin groupCount → ℝ}
    (hmean : |avg w| ≤ 0.12) (hlo : 0.09 ≤ avg (fun j => w j^2))
    (hhi : avg (fun j => w j^2) ≤ 0.31) (hd : ∀ j, |W j - w j| ≤ 0.004) :
    |avg W| ≤ 0.124 ∧ 0.296 ≤ rms W ∧ rms W ≤ 0.561 ∧ 213 < ∑ j, W j^2 := by
  have hmean' : |avg (fun j => W j - w j)| ≤ 0.004 :=
    (avg_abs _).trans (by rw [← avg_const (0.004 : ℝ)]; exact avg_mono hd)
  have ha : |avg W| ≤ 0.124 := by
    rw [avg_sub] at hmean'
    calc
      |avg W| = |(avg W - avg w) + avg w| := by rw [sub_add_cancel]
      _ ≤ |avg W - avg w| + |avg w| := abs_add_le _ _
      _ ≤ 0.124 := by linarith only [hmean', hmean]
  have hwlo : 0.3 ≤ rms w := by
    unfold rms
    have hnonneg : 0 ≤ avg (fun j => w j^2) := avg_nonneg (fun j => sq_nonneg (w j))
    have hsq : (0.3 : ℝ)^2 ≤ avg (fun j => w j^2) :=
      (show (0.3 : ℝ)^2 = 0.09 by norm_num).le.trans hlo
    exact (Real.le_sqrt (by norm_num : (0 : ℝ) ≤ 0.3) hnonneg).mpr hsq
  have hwhi : rms w ≤ 0.557 := by
    unfold rms
    exact (Real.sqrt_le_left (by norm_num)).mpr (hhi.trans (by norm_num))
  have hd₁ : rms (fun j => W j - w j) ≤ 0.004 := rms_le_of_bound (by norm_num) hd
  have hd₂ : rms (fun j => w j - W j) ≤ 0.004 :=
    rms_le_of_bound (by norm_num) (fun j => by rw [abs_sub_comm]; exact hd j)
  have hL : rms w ≤ rms W + 0.004 := by
    have h := rms_triangle W (fun j => w j - W j)
    have he : (fun j => W j + (w j - W j)) = w := by
      funext j
      ring
    rw [he] at h
    exact h.trans (add_le_add le_rfl hd₂)
  have hU : rms W ≤ rms w + 0.004 := by
    have h := rms_triangle w (fun j => W j - w j)
    have he : (fun j => w j + (W j - w j)) = W := by
      funext j
      ring
    rw [he] at h
    exact h.trans (add_le_add le_rfl hd₁)
  have hwL : 0.296 ≤ rms W := by linarith only [hL, hwlo]
  have hwU : rms W ≤ 0.561 := by linarith only [hU, hwhi]
  have hs : (groupCount : ℝ) * rms W ^ 2 = ∑ j, W j^2 := by
    rw [rms_sq]
    unfold avg
    field_simp [groupCount_pos.ne']
  have ht : 213 < (groupCount : ℝ) * (0.296 : ℝ)^2 := by norm_num [groupCount]
  refine ⟨ha, hwL, hwU, ?_⟩
  rw [← hs]
  exact ht.trans_le
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hwL 2) groupCount_pos.le)

theorem sqrt_two_readout_bound : √(2 : ℝ) ≤ 1.415 := by
  rw [Real.sqrt_le_left (by norm_num)]
  norm_num

theorem residual_rms_bound {U : Fin groupCount → ℝ} {μ P : ℝ}
    (hP : |P - μ| ≤ 0.042) (hZ : avg (fun j => (U j - √2 * μ)^2) ≤ 2) :
    rms (fun j => U j - √2 * P) < 1.5 := by
  let Z := fun j => U j - √2 * μ
  have hz : rms Z ≤ √(2 : ℝ) := Real.sqrt_le_sqrt hZ
  have h' := rms_triangle Z (fun _ => √2 * (μ - P))
  have he : (fun j => Z j + √2 * (μ - P)) = fun j => U j - √2 * P := by
    funext j
    unfold Z
    ring
  rw [he, rms_const, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_sub_comm μ P] at h'
  refine h'.trans_lt ?_
  calc
    rms Z + √2 * |P - μ| ≤ √2 + √2 * 0.042 :=
      add_le_add hz (mul_le_mul_of_nonneg_left hP (Real.sqrt_nonneg _))
    _ = √2 * (1 + 0.042) := by ring
    _ ≤ 1.415 * (1 + 0.042) := mul_le_mul_of_nonneg_right sqrt_two_readout_bound (by norm_num)
    _ < 1.5 := by norm_num

theorem terminal_average_bound {U W : Fin groupCount → ℝ} {μ : ℝ}
    (hμ : |μ| ≤ 1) (hWmean : |avg W| ≤ 0.124) (hWrms : rms W ≤ 0.561)
    (hZ : avg (fun j => (U j - √2 * μ)^2) ≤ 2) :
    |avg (fun j => W j * U j)| < 0.97 := by
  let Z := fun j => U j - √2 * μ
  have hz : rms Z ≤ √(2 : ℝ) := Real.sqrt_le_sqrt hZ
  have he : (fun j => W j * U j) =
      fun j => (√2 * μ) * W j + W j * Z j := by
    funext j
    unfold Z
    ring
  rw [he, avg_add, avg_scale]
  refine (abs_add_le _ _).trans_lt ?_
  have hm : |(√2 * μ) * avg W| ≤ √2 * 0.124 := by
    rw [abs_mul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), mul_assoc]
    refine mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _)
    exact (mul_le_mul_of_nonneg_right hμ (abs_nonneg _)).trans (by simpa using hWmean)
  have hr : |avg (fun j => W j * Z j)| ≤ 0.561 * √2 :=
    (avg_cauchy _ _).trans (mul_le_mul hWrms hz (rms_nonneg _) (by norm_num))
  calc
    _ ≤ √2 * 0.124 + 0.561 * √2 := add_le_add hm hr
    _ = √2 * (0.124 + 0.561) := by ring
    _ ≤ 1.415 * (0.124 + 0.561) := mul_le_mul_of_nonneg_right sqrt_two_readout_bound (by norm_num)
    _ < 0.97 := by norm_num

theorem pilot_noise_coefficient_bound {wmean : ℝ} (hmean : |wmean| ≤ 0.124) :
    |1 - gain * √2 * wmean| ≤ 1.08 := by
  have h : |1 - gain * √2 * wmean| ≤ 1 + gain * √2 * |wmean| := by
    rw [sub_eq_add_neg]
    calc
      _ ≤ |(1 : ℝ)| + |-(gain * √2 * wmean)| := abs_add_le _ _
      _ = _ := by
        simp only [abs_one, abs_neg, abs_mul, abs_of_nonneg gain_range.1,
          abs_of_nonneg (Real.sqrt_nonneg _)]
  refine h.trans ?_
  have hm : gain * √2 ≤ 0.42 * 1.415 :=
    mul_le_mul gain_range.2.le sqrt_two_readout_bound (Real.sqrt_nonneg _) (by norm_num)
  have he := mul_le_mul hm hmean (abs_nonneg _) (by norm_num : 0 ≤ (0.42 : ℝ) * 1.415)
  linarith only [he]

end
end V8.RealModel.Readout12
