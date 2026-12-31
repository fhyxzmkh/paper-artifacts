import V8Math.SignedShape
import Mathlib.Probability.Moments.SubGaussian

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real NNReal
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedAdaptiveWeightSq (x : Fin 4 → ℝ) :=
  signedWeight 2 0.497 (rowRead signedContrast4 x)^2

theorem signed_adaptive_weightSq_range (x : Fin 4 → ℝ) :
    signedAdaptiveWeightSq x ∈ Icc (0:ℝ) 1.274 := by
  refine ⟨sq_nonneg _,?_⟩
  have h := pow_le_pow_left₀ (abs_nonneg _) (signedWeight_bound (d := 2) (p := 0.497)
    (by constructor <;> norm_num) (rowRead signedContrast4 x)) 2
  rw [sq_abs,mul_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)] at h
  exact h.trans (by linarith only [biasUnit_bounds.2.1])

theorem signed_abort_probability {k : ℕ} (hk : 2000 ≤ k) {ε : ℝ} {h : ℝ → ℝ}
    (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.015) :
    let P := Measure.pi (fun _ : Fin k => SignedGroupLaw ε h)
    P.real {y | ∑ j, signedAdaptiveWeightSq (y j) < 213} < Real.exp (-14) := by
  intro P
  let _ := hh.prob (show ε ∈ Icc (0:ℝ) 1 from ⟨he.1,he.2.trans (by norm_num)⟩)
  let μ := ∫ x, signedAdaptiveWeightSq x ∂SignedGroupLaw ε h
  let X : Fin k → ((Fin k) → Fin 4 → ℝ) → ℝ := fun j y => μ-signedAdaptiveWeightSq (y j)
  let c : ℝ≥0 := ((1.274:ℝ≥0)/2)^2
  let t := 0.182*(k:ℝ)-213
  have hm : Measurable signedAdaptiveWeightSq :=
    ((signedWeight_meas 2 0.497).comp
      (observeRows_meas (fun _ : Unit => signedContrast4) |> (measurable_pi_apply ()).comp)).pow_const 2
  have hμ : 0.182 < μ := signed_group_adaptive_weight_lower hh he
  have hkR : (2000:ℝ) ≤ k := by exact_mod_cast hk
  have hk0 : (0:ℝ) < k := by linarith
  have ht0 : 0 ≤ t := by dsimp [t]; linarith
  have hind : iIndepFun X P := iIndepFun_pi
    (fun _ => (measurable_const.sub hm).aemeasurable)
  have hsub (j : Fin k) : HasSubgaussianMGF (X j) c P := by
    have hmeas : Measurable (X j) := (measurable_const.sub hm).comp (measurable_pi_apply j)
    have hval (y) : X j y ∈ Icc (μ-1.274) μ :=
      ⟨sub_le_sub_left (signed_adaptive_weightSq_range (y j)).2 μ,
        sub_le_self μ (signed_adaptive_weightSq_range (y j)).1⟩
    have hzero : ∫ y, X j y ∂P = 0 := by
      let mp := measurePreserving_eval (fun _ : Fin k => SignedGroupLaw ε h) j
      have hb : Integrable signedAdaptiveWeightSq (SignedGroupLaw ε h) :=
        Integrable.of_mem_Icc 0 1.274 hm.aemeasurable (ae_of_all _ signed_adaptive_weightSq_range)
      have mF : Measurable (fun x => μ-signedAdaptiveWeightSq x) := measurable_const.sub hm
      have hf := integral_map mp.aemeasurable mF.aestronglyMeasurable
      rw [mp.map_eq] at hf
      change (∫ x, μ-signedAdaptiveWeightSq x ∂SignedGroupLaw ε h) = ∫ y, X j y ∂P at hf
      rw [integral_sub (integrable_const _) hb,integral_const,probReal_univ,one_smul] at hf
      exact hf.symm.trans (sub_self μ)
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas.aemeasurable
      (ae_of_all _ hval) hzero
    have hc : ‖μ-(μ-1.274)‖₊ = (1.274:ℝ≥0) := by
      apply NNReal.eq
      change ‖μ-(μ-1.274)‖ = (1.274:ℝ)
      rw [Real.norm_eq_abs,sub_sub_cancel,abs_of_nonneg (by norm_num)]
    rw [hc] at h
    exact h
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (s := Finset.univ) (fun j _ => hsub j) ht0
  have hset : {y | ∑ j, signedAdaptiveWeightSq (y j) < 213} ⊆ {y | t ≤ ∑ j, X j y} := by
    intro y hy
    change (∑ j, signedAdaptiveWeightSq (y j)) < 213 at hy
    change t ≤ ∑ j, (μ-signedAdaptiveWeightSq (y j))
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
    dsimp [t]
    linarith only [hy,mul_le_mul_of_nonneg_left hμ.le hk0.le]
  refine ((measureReal_mono hset).trans htail).trans_lt ?_
  apply Real.exp_lt_exp.mpr
  have ht1 : (0.0755:ℝ)*k ≤ t := by dsimp [t]; linarith
  have hsq := pow_le_pow_left₀ (by positivity : 0 ≤ (0.0755:ℝ)*k) ht1 2
  have hh₂ : (14:ℝ)*(2*((k:ℝ)*(1.274/2)^2)) < t^2 := by
    nlinarith only [hsq,mul_le_mul_of_nonneg_left hkR hk0.le,hk0]
  have hc : ((∑ _ : Fin k, c : ℝ≥0):ℝ) = (k:ℝ)*(1.274/2)^2 := by
    simp [c,nsmul_eq_mul]
  rw [hc]
  exact (div_lt_iff₀ (by positivity)).mpr (by linarith only [hh₂])

end
end V8.RealModel


