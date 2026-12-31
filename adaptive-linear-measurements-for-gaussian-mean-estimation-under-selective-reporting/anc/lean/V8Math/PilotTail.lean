import V8Math.PilotBase

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem pilotZ_mgf (hp : PilotBand n ε) (hh : BandShape h) (t : ℝ) :
    mgf (pilotZ n ε) (pilotLaw n ε h) t =
    mgf id (shapeLaw ε h) (t*pilotCoeff n ε) ^ n := by
  let _ := hh.prob hp.unit
  have he (y : Fin n → ℝ) : Real.exp (t*pilotZ n ε y) =
      ∏ i, Real.exp (t*pilotCoeff n ε*y i) := by
    simp only [pilotZ,rowRead,Finset.mul_sum,← mul_assoc,Real.exp_sum]
  unfold mgf
  simp_rw [he]
  rw [integral_fintype_prod_eq_prod
    (fun _ : Fin n => fun x : ℝ => Real.exp (t*pilotCoeff n ε*x))]
  simp

theorem pilotZ_exp_int (hp : PilotBand n ε) (hh : BandShape h) (t : ℝ) :
    Integrable (fun y => Real.exp (t*pilotZ n ε y)) (pilotLaw n ε h) := by
  let _ := hh.prob hp.unit
  have hi : 0 < mgf id (shapeLaw ε h) (t*pilotCoeff n ε) :=
    mgf_pos (interior_subset (hh.exp_interior hp.unit _))
  by_contra hn
  have hv := pilotZ_mgf hp hh t
  rw [mgf,integral_undef hn] at hv
  exact (pow_pos hi n).ne hv

theorem pilotZ_cgf (hp : PilotBand n ε) (hh : BandShape h) (t : ℝ) :
    cgf (pilotZ n ε) (pilotLaw n ε h) t ≤
      t*shapeBias h + pilotVar n ε*t^2/2 := by
  have he : cgf (pilotZ n ε) (pilotLaw n ε h) t =
      n * cgf id (shapeLaw ε h) (t*pilotCoeff n ε) := by
    unfold cgf
    rw [pilotZ_mgf hp hh,Real.log_pow]
  rw [he]
  refine (mul_le_mul_of_nonneg_left
    (hh.cgf_upper (ε := ε) ⟨hp.pos.le,hp.hi⟩ (t*pilotCoeff n ε)) (Nat.cast_nonneg n)).trans ?_
  unfold pilotVar
  apply le_of_eq
  linear_combination t*shapeBias h*hp.coeff_cancel + (1.021*t^2/2)*hp.coeff_scale

theorem pilotZ_upper_tail (hp : PilotBand n ε) (hh : BandShape h) {x : ℝ} (hx : 0 ≤ x) :
    (pilotLaw n ε h).real {y | shapeBias h+x ≤ pilotZ n ε y} ≤
      Real.exp (-x^2/(2*pilotVar n ε)) := by
  let _ := hh.prob hp.unit
  have hv := hp.var_pos
  have ht := div_nonneg hx hv.le
  apply (measure_ge_le_exp_cgf (shapeBias h+x) ht (pilotZ_exp_int hp hh _)).trans
  apply Real.exp_le_exp.mpr
  apply (add_le_add le_rfl (pilotZ_cgf hp hh _)).trans
  exact le_of_eq (by field_simp;ring)

theorem pilotZ_lower_tail (hp : PilotBand n ε) (hh : BandShape h) {x : ℝ} (hx : 0 ≤ x) :
    (pilotLaw n ε h).real {y | pilotZ n ε y ≤ shapeBias h-x} ≤
      Real.exp (-x^2/(2*pilotVar n ε)) := by
  let _ := hh.prob hp.unit
  have hv := hp.var_pos
  have ht := neg_nonpos.mpr (div_nonneg hx hv.le)
  apply (measure_le_le_exp_cgf (shapeBias h-x) ht (pilotZ_exp_int hp hh _)).trans
  apply Real.exp_le_exp.mpr
  apply (add_le_add le_rfl (pilotZ_cgf hp hh _)).trans
  exact le_of_eq (by field_simp;ring)

theorem pilotZ_tail (hp : PilotBand n ε) (hh : BandShape h) {x : ℝ} (hx : 0 ≤ x) :
    (pilotLaw n ε h).real {y | x ≤ |pilotZ n ε y-shapeBias h|} ≤
      2*Real.exp (-x^2/(2*pilotVar n ε)) := by
  let _ := hh.prob hp.unit
  rw [two_mul]
  refine le_trans (measureReal_mono ?_) ((measureReal_union_le _ _).trans
    (add_le_add (pilotZ_upper_tail hp hh hx) (pilotZ_lower_tail hp hh hx)))
  intro y hy
  change x ≤ |pilotZ n ε y-shapeBias h| at hy
  rcases le_abs.mp hy with hh'|hh'
  · exact Or.inl (by change shapeBias h+x ≤ pilotZ n ε y; linarith)
  · exact Or.inr (by change pilotZ n ε y ≤ shapeBias h-x; linarith)

end
end V8.RealModel
