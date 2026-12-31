import V8Math.OrderLinear

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

variable {k : ℕ} {τ : ℝ} {f : ℝ → ℝ}

theorem sample_bound (h : Cut n k τ) (c d : ℝ) :
    let L := fun y : Reports n => c+d*(sampleSum (fun x => logExcess τ x^2) y/k)
    Integrable L (uniformSample n) ∧ (∫ y, L y ∂uniformSample n) = c+2*d := by
  intro L
  obtain ⟨hi,he⟩ := sample_mean (n := n) (logExcess_sq h.tp h.upper).1
  refine ⟨(integrable_const _).add ((hi.div_const _).const_mul _),?_⟩
  unfold L
  rw [integral_add (integrable_const _) ((hi.div_const _).const_mul _),integral_const,
    probReal_univ,one_smul,integral_const_mul,integral_div,
    (uniform_excess_moments h.tp h.upper).2,← h.size,mul_div_cancel_right₀ _ h.kp.ne']
  ring

theorem average_major (h : Cut n k τ) {c d : ℝ} (hd : 0 ≤ d)
    (he : ∀ x, 0 < x → |f x| ≤ c+d*logExcess τ x^2)
    {y : Reports n} (hy : ∀ i, 0 < y i) :
    |average k f y| ≤ c+d*(sampleSum (fun x => logExcess τ x^2) y/k) := by
  apply ((average_abs k f y).trans (average_mono hy k (f := fun x => |f x|)
    (g := fun x => c+d*logExcess τ x^2) he)).trans
  rw [average_add k (fun _ => c) (fun x => d*logExcess τ x^2),h.constant,average_smul]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left
    (average_sample hy k (fun _ _ => sq_nonneg _)) hd)

theorem average_expect (h : Cut n k τ) {c d : ℝ} (hd : 0 ≤ d)
    (he : ∀ x, 0 < x → |f x| ≤ c+d*logExcess τ x^2)
    (mf : Measurable f) :
    Integrable (average k f) (uniformSample n) ∧
    |∫ y, average k f y ∂uniformSample n| ≤ c+2*d := by
  have hM := sample_bound h c d
  have hm := (sample_interior n).mono fun y hy => average_major h hd he (y := y) (fun i => (hy i).1)
  have hi := hM.1.mono' (average_meas n k mf).aestronglyMeasurable
    (by simpa only [Real.norm_eq_abs] using hm)
  exact ⟨hi,abs_integral_le_integral_abs.trans ((integral_mono_ae hi.abs hM.1 hm).trans_eq hM.2)⟩

theorem clipped_sq {x : ℝ} (ht : 0 < τ) (hx : 0 < x) :
    clippedLog τ x^2 ≤ 1+logExcess τ x^2 := by
  rcases le_total x τ with h|h
  · have hh : clippedLog τ x = logExcess τ x := by
      rw [← excess_log ht hx,(log_lip ht).low hx h,clipped_at ht,sub_zero]
    rw [hh]
    linarith
  have he : -1 ≤ clippedLog τ x := by
    have h1 := log_le_log (lt_min hx (by positivity)) (min_le_right x (2*τ))
    rw [log_mul (by norm_num : (2:ℝ) ≠ 0) ht.ne'] at h1
    unfold clippedLog
    linarith [log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)]
  have h2 := (log_lip ht).anti ht h
  rw [clipped_at ht] at h2
  nlinarith [sq_nonneg (logExcess τ x)]

theorem clipped_second (h : Cut n k τ) :
    (∫ y, average k (fun x => clippedLog τ x^2) y ∂uniformSample n) ≤ 3 := by
  have hh := average_expect h (f := fun x => clippedLog τ x^2) (c := 1) (d := 1) zero_le_one
    (fun x hx => by rw [abs_of_nonneg (sq_nonneg _),one_mul];exact clipped_sq h.tp hx)
    ((log_lip h.tp).meas.pow_const (2:ℕ))
  exact (le_abs_self _).trans (hh.2.trans (by norm_num))

end Ranks

end
end V8.RealModel
