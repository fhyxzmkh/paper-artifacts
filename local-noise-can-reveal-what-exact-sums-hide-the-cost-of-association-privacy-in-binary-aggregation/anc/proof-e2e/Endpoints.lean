import Paper.Table2DirectRisk
import Paper.Table2PureLower
import Paper.FeedbackProduct
import TwoBit

set_option autoImplicit false
namespace Preprint
open Paper

theorem independentExample (n : ℕ) :
    ∃ Q : Channel 2, PureLDP Q (Real.log 4) ∧ Calibrated Q (fun _ => 1/3) ∧
      IndependentResponse Q (fun _ => 1/3) ∧ D Q n = 0 ∧ (1:ℝ)/3 < 3/7 := by
  have he := Real.log_pos (by norm_num : (1:ℝ) < 4)
  have ht : 0 < (2:ℕ) := by decide
  have e : equalGain (Real.log 4) 2 = 1/3 := by
    let z := Real.log 4 / (2 * ((2:ℕ):ℝ))
    have h : z+z = Real.log 2 := by
      have h4 : Real.log 4 = Real.log 2 + Real.log 2 := by
        rw [← Real.log_mul (by norm_num) (by norm_num)]
        norm_num
      unfold z
      rw [h4]
      push_cast
      ring
    have hx : Real.exp z * Real.exp z = 2 := by
      rw [← Real.exp_add,h,Real.exp_log (by norm_num)]
    change Real.tanh z = _
    rw [Real.tanh_eq,Real.exp_neg]
    have hp := Real.exp_pos z
    field_simp
    nlinarith
  obtain ⟨hp,hd⟩ := equalGainMask_exact_private (n:=n) he ht
  have hc := equalGainMask_calibrated he ht
  have hi : IndependentResponse (equalGainMask he ht).channel (fun _ => equalGain (Real.log 4) 2) :=
    productMask_independentResponse _ _
  rw [e] at hc hi
  exact ⟨_,hp,hc,hi,hd,by norm_num⟩

theorem finiteComparison :
    ∃ q : MaskLaw 256,
      PureLDP q.channel 4 ∧ Calibrated q.channel (fun _ => 987 / 25600) ∧
      Dfb q 65536 ≤ ((2 : ℝ)^40)⁻¹ ∧ D q.channel 65536 ≤ ((2 : ℝ)^40)⁻¹ ∧
      worstLoss q.channel (coordinateAsJoint (fun _ => ScalarRisk.invertGain 65536 (987 / 25600))) ≤
        (257 / 10^5 : ℝ) ∧
      (∀ (Q : Channel 256) (μ : Fin 256 → ℝ), Calibrated Q μ → PureLDP Q 4 →
        D Q 65536 = 0 → (175 / 10^4 : ℝ) ≤ jointRisk 65536 Q) := by
  obtain ⟨q,_,_,hp,hc,hd,hr⟩ := table2DirectInversion_256_4_65536
  refine ⟨q,hp,hc,hd,(D_le_Dfb _ _).trans hd,hr.trans (by norm_num),?_⟩
  intro Q μ hμ hQ h0
  exact le_trans (by norm_num) (pureJointLower_256_4_65536 hμ hQ h0)

end Preprint
