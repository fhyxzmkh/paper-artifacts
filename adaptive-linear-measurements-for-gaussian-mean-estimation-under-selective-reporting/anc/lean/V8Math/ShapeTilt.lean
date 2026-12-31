import V8Math.TiltVariance

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ε : ℝ} {h : ℝ → ℝ}

theorem BandShape.compare (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) {f : ℝ → ℝ}
    (hf : Integrable f standardG) (hn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂shapeLaw ε h) ∈
    Icc ((∫ x, f x ∂standardG)*(1-ε)) ((∫ x, f x ∂standardG)*(1+ε)) := by
  rw [hh.integral he,← integral_mul_const,← integral_mul_const]
  have hi := (hh.weightBound ε).mul_integrable (hh.weightMeas ε) hf
  exact ⟨integral_mono (hf.mul_const _) hi
    (fun x => mul_le_mul_of_nonneg_left (hh.range he.1 x).1 (hn x)),
    integral_mono hi (hf.mul_const _) (fun x => mul_le_mul_of_nonneg_left (hh.range he.1 x).2 (hn x))⟩

theorem BandShape.exp_interior (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    t ∈ interior (integrableExpSet id (shapeLaw ε h)) := by
  have heq : integrableExpSet id (shapeLaw ε h) = univ := Set.eq_univ_of_forall
    (fun s => hh.integrable he (integrable_exp_mul_gaussianReal s))
  simp [heq]

theorem BandShape.tilt_mgf_lower (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    Real.exp (t^2/2)*(1-ε) ≤ mgf id (shapeLaw ε h) t := by
  have hi : Integrable (fun x => Real.exp (t*x)) standardG :=
    integrable_exp_mul_gaussianReal t
  have ha := (hh.compare he hi (fun _ => (Real.exp_pos _).le)).1
  change mgf id (gaussianReal 0 1) t * (1-ε) ≤ _ at ha
  rw [mgf_id_gaussianReal] at ha
  simpa [mgf] using ha

theorem BandShape.tilt_mgf_upper (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    (∫ x, (x-t)^2 * Real.exp (t*x) ∂shapeLaw ε h) ≤ Real.exp (t^2/2)*(1+ε) := by
  have hi : Integrable (fun x => (x-t)^2 * Real.exp (t*x)) standardG := by
    by_contra hn
    have hx := tilted_reference t
    rw [integral_undef hn] at hx
    exact (Real.exp_pos _).ne hx
  have hb := (hh.compare he hi (fun x => mul_nonneg (sq_nonneg _) (Real.exp_pos _).le)).2
  rwa [tilted_reference] at hb

theorem BandShape.curvature (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.01) (t : ℝ) :
    iteratedDeriv 2 (cgf id (shapeLaw ε h)) t ≤ 1.021 := by
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  let _ := hh.prob he'
  have ht := hh.exp_interior he' t
  have hp : 0 < mgf id (shapeLaw ε h) t := mgf_pos (interior_subset ht)
  have hv := tilted_second_id ht t
  apply le_trans (le_add_of_nonneg_right (sq_nonneg (deriv (cgf id (shapeLaw ε h)) t-t)))
  rw [← hv,div_le_iff₀ hp]
  apply (hh.tilt_mgf_upper he' t).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (hh.tilt_mgf_lower he' t) (by norm_num : (0:ℝ) ≤ 1.021))
  rw [mul_left_comm (1.021:ℝ)]
  exact mul_le_mul_of_nonneg_left (by linarith [he.2]) (Real.exp_pos _).le

theorem BandShape.cgf_upper (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.01) (t : ℝ) :
    cgf id (shapeLaw ε h) t ≤ t*(capBiasUnit*ε*shapeBias h)+1.021*t^2/2 := by
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  let _ := hh.prob he'
  rw [← hh.mean he']
  exact cgf_upper_of_curvature (hh.exp_interior he') (hh.curvature he) t

end
end V8.RealModel
