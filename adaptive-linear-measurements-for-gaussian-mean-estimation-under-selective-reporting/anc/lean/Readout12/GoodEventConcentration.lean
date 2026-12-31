import V8Math.SignedRiskLaws
import Mathlib.Probability.Moments.SubGaussian

open Real MeasureTheory ProbabilityTheory Set
open scoped NNReal
set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace V8.RealModel.Readout12

noncomputable section

theorem readout_average_upper {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {f : Ω → ℝ} (hf : Measurable f) {l u d : ℝ} (hlu : l < u)
    (hr : ∀ x, f x ∈ Icc l u) (hd : 0 ≤ d) :
    (copies P k).real {z | (∫ x, f x ∂P) + d ≤ signedAverage f z} ≤
      exp (-2*(k:ℝ)*d^2/(u-l)^2) := by
  let m := ∫ x, f x ∂P
  let X := fun (i : Fin k) (z : Fin k → Ω) => f (z i) - m
  let c : ℝ≥0 := ⟨((u-l)/2)^2, sq_nonneg _⟩
  have hki : (0:ℝ) < k := by exact_mod_cast hk
  have hm := hf.sub_const m
  have hind : iIndepFun X (copies P k) := iIndepFun_pi (fun _ => hm.aemeasurable)
  have hsub (i : Fin k) : HasSubgaussianMGF (X i) c (copies P k) := by
    have hmeas : Measurable (X i) := hm.comp (measurable_pi_apply (X := fun _ : Fin k => Ω) i)
    have hrange (z : Fin k → Ω) : X i z ∈ Icc (l-m) (u-m) :=
      ⟨sub_le_sub_right (hr (z i)).1 _, sub_le_sub_right (hr (z i)).2 _⟩
    have hi : Integrable f P :=
      Integrable.of_mem_Icc l u hf.aemeasurable (ae_of_all _ hr)
    have hz : (∫ z, X i z ∂copies P k) = 0 := by
      let mp := measurePreserving_eval (fun _ : Fin k => P) i
      have he := integral_map mp.aemeasurable hm.aestronglyMeasurable
      rw [mp.map_eq] at he
      change (∫ x, f x-m ∂P) = ∫ z, X i z ∂copies P k at he
      rw [integral_sub hi (integrable_const _), integral_const, probReal_univ, one_smul] at he
      exact he.symm.trans (sub_self m)
    have h := hasSubgaussianMGF_of_mem_Icc_of_integral_eq_zero hmeas.aemeasurable
      (ae_of_all _ hrange) hz
    have hnorm : ‖(u-m)-(l-m)‖₊ = (⟨u-l,sub_nonneg.mpr hlu.le⟩ : ℝ≥0) := by
      apply NNReal.eq
      change ‖(u-m)-(l-m)‖ = u-l
      rw [Real.norm_eq_abs, show (u-m)-(l-m)=u-l by ring, abs_of_nonneg (sub_nonneg.mpr hlu.le)]
    rw [hnorm] at h
    exact h
  have htail := HasSubgaussianMGF.measure_sum_ge_le_of_iIndepFun hind
    (s := Finset.univ) (fun j _ => hsub j) (mul_nonneg hki.le hd)
  have hset : {z | m+d ≤ signedAverage f z} ⊆ {z | (k:ℝ)*d ≤ ∑ j, X j z} := by
    intro z hz
    change m+d ≤ (∑ j, f (z j))/(k:ℝ) at hz
    have h := (le_div_iff₀ hki).mp hz
    change (k:ℝ)*d ≤ ∑ j, (f (z j)-m)
    rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    nlinarith only [h]
  have hc : ((∑ _ : Fin k, c : ℝ≥0):ℝ) = (k:ℝ)*((u-l)/2)^2 := by
    rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    rfl
  rw [hc] at htail
  have he : -((k:ℝ)*d)^2/(2*((k:ℝ)*((u-l)/2)^2)) = -2*(k:ℝ)*d^2/(u-l)^2 := by
    field_simp [hki.ne', sub_ne_zero.mpr hlu.ne']
  change (copies P k).real {z | m+d ≤ signedAverage f z} ≤ _
  exact (measureReal_mono hset).trans (htail.trans_eq (congrArg exp he))

theorem readout_average_lower {Ω : Type} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P] {k : ℕ} (hk : 0 < k)
    {f : Ω → ℝ} (hf : Measurable f) {l u d : ℝ} (hlu : l < u)
    (hr : ∀ x, f x ∈ Icc l u) (hd : 0 ≤ d) :
    (copies P k).real {z | signedAverage f z ≤ (∫ x, f x ∂P) - d} ≤
      exp (-2*(k:ℝ)*d^2/(u-l)^2) := by
  have h := readout_average_upper (P := P) hk hf.neg (neg_lt_neg hlu)
    (fun x => ⟨neg_le_neg (hr x).2, neg_le_neg (hr x).1⟩) hd
  have hs : {z : Fin k → Ω | (∫ x, (-f) x ∂P) + d ≤ signedAverage (-f) z} =
      {z | signedAverage f z ≤ (∫ x, f x ∂P) - d} := by
    ext z
    simp only [mem_ofPred_eq, signedAverage, Pi.neg_apply, Finset.sum_neg_distrib, neg_div, integral_neg]
    constructor <;> intro h <;> linarith
  rw [hs, show -l - -u = u-l by ring] at h
  exact h

end

end V8.RealModel.Readout12
