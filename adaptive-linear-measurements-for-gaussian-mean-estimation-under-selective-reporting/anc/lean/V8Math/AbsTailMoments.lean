import V8Math.PairPhi

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

theorem oddGaussianTail_pos_moment (n : ℕ) :
    (∫ x in Ioi (0:ℝ), oddGaussianTail x ^ n ∂standardG) = 1/(2*((n:ℝ)+1)) := by
  let f := fun x => oddGaussianTail x ^ (n+1)
  let g := fun x => phi x * oddGaussianTail x ^ n
  let a := 2*((n:ℝ)+1)
  have hd (x : ℝ) (_ : x ∈ Ici 0) : HasDerivAt f (a*g x) x := by
    have h := (dOddGaussianTail x).pow (n+1)
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one] at h
    unfold f a g
    convert h using 1
    ring
  have hn (x : ℝ) (hx : x ∈ Ioi 0) : 0 ≤ a*g x :=
    mul_nonneg (by unfold a;positivity) (mul_nonneg (phi_pos _).le
      (pow_nonneg (oddGaussianTail_nonneg (le_of_lt hx)) n))
  have h := integral_Ioi_of_hasDerivAt_of_nonneg' hd hn (oddGaussianTail_limit.pow (n+1))
  rw [integral_const_mul,one_pow,show f 0 = 0 by simp [f,oddGaussianTail_zero],sub_zero] at h
  rw [← integral_indicator measurableSet_Ioi,
    integral_gaussianReal_eq_integral_smul (by norm_num : (1:NNReal) ≠ 0)]
  have he (x : ℝ) : gaussianPDFReal 0 1 x •
      (Ioi (0:ℝ)).indicator (fun z => oddGaussianTail z ^ n) x = (Ioi (0:ℝ)).indicator g x := by
    by_cases hx : x ∈ Ioi (0:ℝ) <;> simp [hx,g,phi,smul_eq_mul]
  simp_rw [he]
  rw [integral_indicator measurableSet_Ioi,eq_div_iff (by positivity),mul_comm]
  exact h

theorem gaussian_reflection {f : ℝ → ℝ} (mf : Measurable f) :
    (∫ y, f (-y) ∂standardG) = ∫ y, f y ∂standardG := by
  have h := integral_map (μ := standardG) (φ := fun y : ℝ => -y)
    measurable_neg.aemeasurable mf.aestronglyMeasurable
  have he : standardG.map (fun y : ℝ => -y) = standardG := by
    simp [standardG,gaussianReal_map_neg]
  rw [he] at h
  exact h.symm

theorem oddGaussianTail_abs_int (n : ℕ) :
    Integrable (fun x => |oddGaussianTail x| ^ n) standardG := by
  have h := oddGaussianTail_meas
  apply Integrable.of_bound (Measurable.aestronglyMeasurable (by fun_prop)) 1
  exact ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (pow_nonneg (abs_nonneg _) _)]
    exact pow_le_one₀ (abs_nonneg _) (oddGaussianTail_bound _)

theorem oddGaussianTail_abs_moment (n : ℕ) :
    (∫ x, |oddGaussianTail x| ^ n ∂standardG) = 1/((n:ℝ)+1) := by
  let f := (Ioi (0:ℝ)).indicator (fun x => oddGaussianTail x ^ n)
  have mf : Measurable f := (oddGaussianTail_meas.pow_const n).indicator measurableSet_Ioi
  have hi : Integrable f standardG := by
    apply Integrable.indicator _ measurableSet_Ioi
    apply Integrable.of_bound (oddGaussianTail_meas.pow_const n).aestronglyMeasurable 1
    exact ae_of_all _ fun x => by
      rw [norm_pow,Real.norm_eq_abs]
      exact pow_le_one₀ (abs_nonneg _) (oddGaussianTail_bound _)
  have hp : MeasurePreserving (fun x : ℝ => -x) standardG standardG :=
    ⟨measurable_neg,by simp [standardG,gaussianReal_map_neg]⟩
  have hj : Integrable (fun x => f (-x)) standardG := by
    apply (integrable_map_measure (f := fun x : ℝ => -x) mf.aestronglyMeasurable hp.aemeasurable).mp
    rwa [hp.map_eq]
  have he : (fun x => |oddGaussianTail x| ^ n) =ᵐ[standardG] fun x => f x + f (-x) := by
    filter_upwards [normal_avoid 0] with x hx
    rcases lt_or_gt_of_ne hx with hl|hr
    · have h := abs_of_nonneg (oddGaussianTail_nonneg (neg_pos.mpr hl).le)
      rw [oddGaussianTail_odd,abs_neg] at h
      simp [f,not_lt.mpr hl.le,neg_pos.mpr hl,h,oddGaussianTail_odd]
    · simp [f,hr,not_lt.mpr hr.le,abs_of_nonneg (oddGaussianTail_nonneg hr.le)]
  rw [integral_congr_ae he,integral_add hi hj,gaussian_reflection mf]
  unfold f
  rw [integral_indicator measurableSet_Ioi,oddGaussianTail_pos_moment]
  field_simp
  ring

end
end V8.RealModel
