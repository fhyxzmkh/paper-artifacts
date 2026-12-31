import V8Math.MillPilot

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {h : ℝ → ℝ}

def millVar (n : ℕ) := 1.025*pilotScale n 0.012

theorem MillPilot.millVar_pos (hp : MillPilot n) : 0 < millVar n :=
  mul_pos (by norm_num) hp.scale_pos

theorem mill_curvature (hh : BandShape h) (t : ℝ) :
    iteratedDeriv 2 (cgf id (shapeLaw 0.012 h)) t ≤ 1.012/0.988 := by
  let _ := hh.prob mill_band
  have ht := hh.exp_interior mill_band t
  have hp : 0 < mgf id (shapeLaw 0.012 h) t := mgf_pos (interior_subset ht)
  apply le_trans (le_add_of_nonneg_right (sq_nonneg (deriv (cgf id (shapeLaw 0.012 h)) t-t)))
  rw [← tilted_second_id ht t,div_le_iff₀ hp]
  apply (hh.tilt_mgf_upper mill_band t).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh.tilt_mgf_lower mill_band t)
    (by norm_num : (0:ℝ) ≤ 1.012/0.988))
  exact le_of_eq (by ring)

theorem mill_cgf_upper (hh : BandShape h) (t : ℝ) :
    cgf id (shapeLaw 0.012 h) t ≤ t*millUnit*shapeBias h+1.025*t^2/2 := by
  let _ := hh.prob mill_band
  have he := cgf_upper_of_curvature (hh.exp_interior mill_band)
    (fun s => (mill_curvature hh s).trans (by norm_num : (1.012:ℝ)/0.988 ≤ 1.025)) t
  rwa [hh.mean mill_band,← millUnit,← mul_assoc t] at he

theorem mill_pilot_mgf (n : ℕ) (hh : BandShape h) (t : ℝ) :
    mgf (pilotZ n 0.012) (pilotLaw n 0.012 h) t =
    mgf id (shapeLaw 0.012 h) (t*pilotCoeff n 0.012) ^ n := by
  let _ := hh.prob mill_band
  have he (y : Fin n → ℝ) : Real.exp (t*pilotZ n 0.012 y) =
      ∏ i, Real.exp (t*pilotCoeff n 0.012*y i) := by
    simp only [pilotZ,rowRead,Finset.mul_sum,← mul_assoc,Real.exp_sum]
  unfold mgf
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod
    (fun _ : Fin n => fun x : ℝ => Real.exp (t*pilotCoeff n 0.012*x))]
  simp

theorem mill_pilot_exp_int (n : ℕ) (hh : BandShape h) (t : ℝ) :
    Integrable (fun y => Real.exp (t*pilotZ n 0.012 y)) (pilotLaw n 0.012 h) := by
  let _ := hh.prob mill_band
  have hi : 0 < mgf id (shapeLaw 0.012 h) (t*pilotCoeff n 0.012) :=
    mgf_pos (interior_subset (hh.exp_interior mill_band _))
  by_contra hn
  have hv := mill_pilot_mgf n hh t
  rw [mgf,integral_undef hn] at hv
  exact (pow_pos hi n).ne hv

theorem mill_pilot_cgf (hp : MillPilot n) (hh : BandShape h) (t : ℝ) :
    cgf (pilotZ n 0.012) (pilotLaw n 0.012 h) t ≤
      t*shapeBias h + millVar n*t^2/2 := by
  have he : cgf (pilotZ n 0.012) (pilotLaw n 0.012 h) t =
      n * cgf id (shapeLaw 0.012 h) (t*pilotCoeff n 0.012) := by
    unfold cgf
    rw [mill_pilot_mgf n hh,Real.log_pow]
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (mill_cgf_upper hh (t*pilotCoeff n 0.012)) (Nat.cast_nonneg n)).trans ?_
  unfold millVar
  apply le_of_eq
  linear_combination t*shapeBias h*hp.coeff_cancel + (1.025*t^2/2)*hp.coeff_scale

theorem mill_pilot_upper_tail (hp : MillPilot n) (hh : BandShape h) {x : ℝ} (hx : 0 ≤ x) :
    (pilotLaw n 0.012 h).real {y | shapeBias h+x ≤ pilotZ n 0.012 y} ≤
      Real.exp (-x^2/(2*millVar n)) := by
  let _ := hh.prob mill_band
  have hv := hp.millVar_pos
  have ht := div_nonneg hx hv.le
  apply (measure_ge_le_exp_cgf (shapeBias h+x) ht (mill_pilot_exp_int n hh _)).trans
  apply Real.exp_le_exp.mpr
  apply (add_le_add le_rfl (mill_pilot_cgf hp hh _)).trans
  exact le_of_eq (by field_simp;ring)

theorem mill_pilot_lower_tail (hp : MillPilot n) (hh : BandShape h) {x : ℝ} (hx : 0 ≤ x) :
    (pilotLaw n 0.012 h).real {y | pilotZ n 0.012 y ≤ shapeBias h-x} ≤
      Real.exp (-x^2/(2*millVar n)) := by
  let _ := hh.prob mill_band
  have hv := hp.millVar_pos
  have ht := neg_nonpos.mpr (div_nonneg hx hv.le)
  apply (measure_le_le_exp_cgf (shapeBias h-x) ht (mill_pilot_exp_int n hh _)).trans
  apply Real.exp_le_exp.mpr
  apply (add_le_add le_rfl (mill_pilot_cgf hp hh _)).trans
  exact le_of_eq (by field_simp;ring)

theorem mill_pilot_tail (hp : MillPilot n) (hh : BandShape h) {x : ℝ} (hx : 0 ≤ x) :
    (pilotLaw n 0.012 h).real {y | x ≤ |pilotZ n 0.012 y-shapeBias h|} ≤
      2*Real.exp (-x^2/(2*millVar n)) := by
  let _ := hh.prob mill_band
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (mill_pilot_upper_tail hp hh hx) (mill_pilot_lower_tail hp hh hx)))
  intro y hy
  change x ≤ |pilotZ n 0.012 y-shapeBias h| at hy
  rcases le_abs.mp hy with hh'|hh'
  · exact Or.inl (by change shapeBias h+x ≤ pilotZ n 0.012 y; linarith)
  · exact Or.inr (by change pilotZ n 0.012 y ≤ shapeBias h-x; linarith)

end
end V8.RealModel
