import Readout12.Setup
import V8Math.BatchMoment

open MeasureTheory Real
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel.Readout12
noncomputable section

theorem groupCount_pos : (0 : ℝ) < groupCount := by norm_num [groupCount]

theorem avg_mono {x y : Fin groupCount → ℝ} (h : ∀ j, x j ≤ y j) : avg x ≤ avg y :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ => h j) groupCount_pos.le

theorem avg_nonneg {x : Fin groupCount → ℝ} (h : ∀ j, 0 ≤ x j) : 0 ≤ avg x :=
  div_nonneg (Finset.sum_nonneg fun j _ => h j) groupCount_pos.le

theorem avg_const (a : ℝ) : avg (fun _ => a) = a := by
  simp only [avg, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  rw [mul_comm, mul_div_cancel_right₀ _ groupCount_pos.ne']

theorem avg_add (x y : Fin groupCount → ℝ) :
    avg (fun j => x j + y j) = avg x + avg y := by
  simp only [avg, Finset.sum_add_distrib, add_div]

theorem avg_sub (x y : Fin groupCount → ℝ) :
    avg (fun j => x j - y j) = avg x - avg y := by
  simp only [avg, Finset.sum_sub_distrib, sub_div]

theorem avg_scale (a : ℝ) (x : Fin groupCount → ℝ) :
    avg (fun j => a * x j) = a * avg x := by
  simp only [avg, ← Finset.mul_sum]
  ring

theorem avg_abs (x : Fin groupCount → ℝ) :
    |avg x| ≤ avg (fun j => |x j|) := by
  unfold avg
  rw [abs_div, abs_of_pos groupCount_pos]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) groupCount_pos.le

def rms (x : Fin groupCount → ℝ) : ℝ := √(avg (fun j => x j ^ 2))

theorem rms_nonneg (x : Fin groupCount → ℝ) : 0 ≤ rms x := Real.sqrt_nonneg _

theorem rms_sq (x : Fin groupCount → ℝ) : rms x ^ 2 = avg (fun j => x j ^ 2) :=
  Real.sq_sqrt (avg_nonneg fun _ => sq_nonneg _)

theorem rms_const (a : ℝ) : rms (fun _ => a) = |a| := by
  rw [rms, avg_const, Real.sqrt_sq_eq_abs]

theorem rms_le_of_bound {x : Fin groupCount → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ j, |x j| ≤ a) : rms x ≤ a := by
  have hs : avg (fun j => x j ^ 2) ≤ a ^ 2 := by
    rw [← avg_const (a^2)]
    exact avg_mono fun j => by simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (h j) 2
  exact (Real.sqrt_le_sqrt hs).trans_eq (Real.sqrt_sq ha)

theorem avg_cauchy (x y : Fin groupCount → ℝ) :
    |avg (fun j => x j * y j)| ≤ rms x * rms y := by
  have hsum := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x y
  have hsq : (avg (fun j => x j * y j))^2 ≤ (rms x * rms y)^2 := by
    rw [mul_pow, rms_sq, rms_sq]
    unfold avg
    rw [div_pow, div_mul_div_comm, ← pow_two]
    exact div_le_div_of_nonneg_right hsum (sq_nonneg _)
  exact abs_le_of_sq_le_sq hsq (mul_nonneg (rms_nonneg _) (rms_nonneg _))

theorem avg_abs_cauchy (x : Fin groupCount → ℝ) :
    avg (fun j => |x j|) ≤ rms x := by
  have hc := avg_cauchy (fun j => |x j|) (fun _ => 1)
  have he : rms (fun j => |x j|) = rms x := by
    simp only [rms, sq_abs]
  simpa only [mul_one, he, rms_const, abs_one, abs_of_nonneg (avg_nonneg fun _ => abs_nonneg _)]
    using hc

theorem rms_triangle (x y : Fin groupCount → ℝ) :
    rms (fun j => x j + y j) ≤ rms x + rms y := by
  have hexpand : (fun j => (x j + y j)^2) =
      fun j => x j^2 + y j^2 + 2 * (x j * y j) := by
    funext j
    ring
  have hu : rms (fun j => x j + y j)^2 ≤ (rms x + rms y)^2 := by
    rw [rms_sq, hexpand, avg_add, avg_add, avg_scale, ← rms_sq x, ← rms_sq y]
    nlinarith only [(le_abs_self _).trans (avg_cauchy x y)]
  exact (le_of_abs_le (abs_le_of_sq_le_sq hu (add_nonneg (rms_nonneg _) (rms_nonneg _))))

theorem rms_sub (x y : Fin groupCount → ℝ) :
    rms (fun j => x j - y j) ≤ rms x + rms y := by
  have h := rms_triangle x (fun j => -y j)
  simpa only [sub_eq_add_neg, rms, neg_sq] using h

end
end V8.RealModel.Readout12
