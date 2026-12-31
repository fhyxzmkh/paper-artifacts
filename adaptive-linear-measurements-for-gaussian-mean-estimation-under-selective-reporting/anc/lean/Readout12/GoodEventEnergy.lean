import Readout12.Setup
import V8Math.DensityCeiling
import V8Math.ProjectedPairMoments
import V8Math.SignedRiskLaws
import Mathlib.MeasureTheory.Integral.Pi

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace V8.RealModel.Readout12

noncomputable section

private def totalExp (x : ℝ) : ℝ := exp (x^2/4)

private theorem totalExp_meas : Measurable totalExp := by
  unfold totalExp
  fun_prop

private theorem totalExp_gaussian :
    Integrable totalExp standardG ∧ (∫ x, totalExp x ∂standardG) = √2 := by
  have hPDF (x : ℝ) :
      gaussianPDFReal 0 1 x * totalExp x = (√(2*π))⁻¹ * exp (-(1/4:ℝ)*x^2) := by
    unfold gaussianPDFReal totalExp
    norm_num
    rw [mul_assoc, ← exp_add]
    congr 1
    ring
  constructor
  · rw [standardG, gaussianReal_of_var_ne_zero _ one_ne_zero,
      integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF _ _)
        (ae_of_all _ fun _ => gaussianPDF_lt_top)]
    simp_rw [gaussianPDF, ENNReal.toReal_ofReal (gaussianPDFReal_nonneg _ _ _),
      smul_eq_mul, hPDF]
    exact (integrable_exp_neg_mul_sq (by norm_num : (0:ℝ) < 1/4)).const_mul _
  · rw [standardG, integral_gaussianReal_eq_integral_smul one_ne_zero]
    simp_rw [smul_eq_mul, hPDF]
    rw [integral_const_mul, integral_gaussian]
    apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow, inv_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
      Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)]
    field_simp [pi_ne_zero]
    norm_num

private theorem readout_shape_ceiling {h : ℝ → ℝ} (hh : BandShape h) :
    DensityCeiling (shapeLaw epsilon h) standardG (1+epsilon) := by
  refine ⟨by norm_num [epsilon],?_⟩
  rw [shapeLaw, ← withDensity_const]
  exact withDensity_mono (ae_of_all _ fun x =>
    ENNReal.ofReal_le_ofReal (hh.range (by norm_num [epsilon]) x).2)

theorem readout_group_total_eq_pair (x : Fin 4 → ℝ) :
    rowRead signedTotal2 x = rawPair (x 0,x 1) := by
  simp [rowRead, signedTotal2, Fin.sum_univ_succ, rawPair, div_eq_mul_inv]
  ring

private theorem readout_group_total_law {h : ℝ → ℝ} (hh : BandShape h) :
    MeasurePreserving (rowRead signedTotal2) (SignedGroupLaw epsilon h)
      (rawPairLaw (shapeLaw epsilon h)) := by
  let _ := hh.prob (show epsilon ∈ Icc (0:ℝ) 1 by constructor <;> norm_num [epsilon])
  have hpair := projected_pair_report_law (P := shapeLaw epsilon h)
    (i := (0:Fin 4)) (j := (1:Fin 4)) (by decide)
  have hm : MeasurePreserving rawPair ((shapeLaw epsilon h).prod (shapeLaw epsilon h))
      (rawPairLaw (shapeLaw epsilon h)) := ⟨rawPair_meas,rfl⟩
  have he : rowRead signedTotal2 = rawPair ∘ (fun x : Fin 4 → ℝ => (x 0,x 1)) :=
    funext readout_group_total_eq_pair
  rw [he]
  exact hm.comp hpair

/-- The exponential moment of the centered total uses only the two accessed
coordinates, so the density factor is squared. -/
theorem readout_group_total_exponential {h : ℝ → ℝ} (hh : BandShape h) :
    let f := fun x : Fin 4 → ℝ => exp (rowRead signedTotal2 x ^ 2/4)
    Integrable f (SignedGroupLaw epsilon h) ∧
      (∫ x, f x ∂SignedGroupLaw epsilon h) ≤ (1+epsilon)^2*√2 := by
  intro f
  have hc := readout_shape_ceiling hh
  have hp : DensityCeiling (rawPairLaw (shapeLaw epsilon h)) standardG ((1+epsilon)^2) := by
    rw [sq]
    exact (hc.prod hc).map rawPair_preserving
  have hl := readout_group_total_law hh
  refine ⟨hl.integrable_comp_of_integrable (hp.int totalExp_gaussian.1),?_⟩
  change (∫ x, totalExp (rowRead signedTotal2 x) ∂SignedGroupLaw epsilon h) ≤ _
  rw [← preserved_integral hl totalExp_meas, ← totalExp_gaussian.2]
  exact hp.integral totalExp_gaussian.1 (fun _ => exp_pos _ |>.le)

private theorem readout_exp_total_le :
    (1+epsilon)^2*√(2:ℝ) ≤ exp 0.4 := by
  have hs : √(2 : ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
  have hex := Real.sum_le_exp_of_nonneg (by norm_num : (0:ℝ) ≤ 0.4) 3
  norm_num [Finset.sum_range_succ] at hex
  exact (mul_le_mul_of_nonneg_left hs (sq_nonneg _)).trans
    (by norm_num [epsilon]; linarith only [hex])

/-- Exponential Markov for the average of the squares of the centered totals. -/
theorem readout_group_energy_tail {h : ℝ → ℝ} (hh : BandShape h) {k : ℕ} (hk : 0 < k) :
    (copies (SignedGroupLaw epsilon h) k).real
      {z | 2 < signedAverage (fun x : Fin 4 → ℝ => rowRead signedTotal2 x ^ 2) z} ≤
      exp (-(k:ℝ)/10) := by
  let _ := hh.prob (show epsilon ∈ Icc (0:ℝ) 1 by constructor <;> norm_num [epsilon])
  let P := SignedGroupLaw epsilon h
  let f := fun x : Fin 4 → ℝ => exp (rowRead signedTotal2 x ^ 2/4)
  let F := fun z : Fin k → Fin 4 → ℝ => ∏ i, f (z i)
  let c := exp ((k:ℝ)/2)
  obtain ⟨hI,hB⟩ := readout_group_total_exponential hh
  have hI : Integrable f P := hI
  have hint : Integrable F (copies P k) :=
    Integrable.fintype_prod (fun _ : Fin k => hI)
  have hm : 0 ≤ ∫ x, f x ∂P := integral_nonneg fun _ => (exp_pos _).le
  have ht : (∫ z, F z ∂copies P k) ≤ exp (0.4 * (k:ℝ)) := by
    unfold F
    rw [integral_fintype_prod_eq_pow, Fintype.card_fin]
    have hex := pow_le_pow_left₀ hm (hB.trans readout_exp_total_le) k
    rw [← exp_natCast_mul, mul_comm] at hex
    exact hex
  have hset : {z | 2 < signedAverage (fun x : Fin 4 → ℝ => rowRead signedTotal2 x ^ 2) z} ⊆
      {z | c ≤ F z} := by
    intro z hz
    have hkR : (0:ℝ) < k := by exact_mod_cast hk
    change 2 < (∑ j, rowRead signedTotal2 (z j)^2)/(k:ℝ) at hz
    have hz' := (lt_div_iff₀ hkR).mp hz
    change exp ((k:ℝ)/2) ≤ (∏ j, exp (rowRead signedTotal2 (z j)^2/4))
    rw [← exp_sum, ← Finset.sum_div]
    exact exp_le_exp.mpr (by linarith)
  refine (measureReal_mono hset).trans ?_
  have ha := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all (copies P k) (fun z : Fin k → Fin 4 → ℝ =>
      show 0 ≤ F z from Finset.prod_nonneg (fun i _ => (exp_pos _).le))) hint c
  have hc : 0 < c := exp_pos _
  apply le_trans (show (copies P k).real {z | c ≤ F z} ≤
      exp (0.4 * (k:ℝ))/c from
    (le_div_iff₀ hc).mpr (by simpa only [mul_comm] using ha.trans ht))
  unfold c
  rw [← exp_sub]
  exact exp_le_exp.mpr (by linarith only)

end

end V8.RealModel.Readout12
