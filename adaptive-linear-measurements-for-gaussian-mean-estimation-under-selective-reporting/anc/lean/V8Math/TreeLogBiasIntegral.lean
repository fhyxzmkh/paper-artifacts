import V8Math.TreeLogBias

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel
noncomputable section
namespace Search

private theorem inverseCube_integral {r : ℝ} (hr : 0 < r) :
    let g := (Ici r).indicator (fun x : ℝ => x ^ (-3:ℝ))
    Integrable g volume ∧ (∫ x, g x) = 1/(2*r^2) := by
  intro g
  have hIoi := integrableOn_Ioi_rpow_of_lt (by norm_num : (-3:ℝ) < -1) hr
  have hIci := (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr hIoi
  refine ⟨(integrable_indicator_iff measurableSet_Ici).mpr hIci,?_⟩
  dsimp only [g]
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,integral_Ioi_rpow_of_lt (by norm_num) hr]
  norm_num
  ring

private theorem symmetric_inverseCube_integral {r : ℝ} (hr : 0 < r) :
    let g := {x : ℝ | r ≤ |x|}.indicator (fun x => 1/|x|^3)
    Integrable g volume ∧ (∫ x, g x) = 1/r^2 := by
  intro g
  let f := (Ici r).indicator (fun x : ℝ => x^(-3:ℝ))
  have hF := inverseCube_integral hr
  have hEq (x : ℝ) : g x = f |x| := by
    by_cases hx : r ≤ |x|
    · dsimp only [g,f]
      rw [indicator_of_mem (show x ∈ {x : ℝ | r ≤ |x|} from hx),
        indicator_of_mem (show |x| ∈ Ici r from hx),rpow_neg (abs_nonneg _)]
      norm_num [one_div]
    · dsimp only [g,f]
      rw [indicator_of_notMem (show x ∉ {x : ℝ | r ≤ |x|} from hx),
        indicator_of_notMem (show |x| ∉ Ici r from hx)]
  have hP : IntegrableOn g (Ioi (0:ℝ)) := by
    refine hF.1.integrableOn.congr_fun (fun x hx => ?_) measurableSet_Ioi
    rw [hEq,abs_of_pos (show 0 < x from hx)]
  have hN : IntegrableOn g (Iic (0:ℝ)) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let iso : MeasurableEmbedding (fun x : ℝ => -x) := (Homeomorph.neg ℝ).measurableEmbedding
    rw [iso.integrableOn_map_iff]
    simp_rw [Function.comp_def,hEq,abs_neg,neg_preimage,neg_Iic,neg_zero]
    refine (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr ?_
    exact hP.congr_fun (fun x _ => hEq x) measurableSet_Ioi
  have hInt : Integrable g volume := by
    have h := hN.union hP
    rwa [Iic_union_Ioi,integrableOn_univ] at h
  have hEqI : ∫ x in Ioi (0:ℝ), f x = ∫ x, f x := by
    dsimp only [f]
    rw [← integral_indicator measurableSet_Ioi]
    apply integral_congr_ae (ae_of_all _ _)
    intro x
    by_cases hx : r ≤ x
    · rw [indicator_of_mem (show x ∈ Ioi (0:ℝ) from hr.trans_le hx)]
    · simp [indicator_apply,hx]
  refine ⟨hInt,?_⟩
  simp_rw [hEq]
  rw [integral_comp_abs,hEqI,hF.2]
  ring

theorem capBiasLogEnvelope_meas (k ζ C H : ℝ) : Measurable (capBiasLogEnvelope k ζ C H) := by
  unfold capBiasLogEnvelope lowCapBiasEnvelope highCapBiasEnvelope nearCapBiasEnvelope middleCapBiasEnvelope
  have h : Measurable (fun x : ℝ => |x-log k|) :=
    continuous_abs.measurable.comp (measurable_id'.sub_const (log k))
  exact (((measurable_id'.exp.const_mul _).indicator measurableSet_Iic).add
    ((measurable_id'.neg.exp.const_mul _).indicator measurableSet_Ici)).add
      (measurable_const.indicator measurableSet_Icc) |>.add
      ((measurable_const.div (h.pow_const 3)).indicator (measurableSet_le measurable_const h))

theorem capBiasLogEnvelope_integral {k ζ C H : ℝ} (hk : 0 < k) (hH : 0 < H) :
    Integrable (capBiasLogEnvelope k ζ C H) volume ∧
    (∫ s, capBiasLogEnvelope k ζ C H s) = 14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2 := by
  have hs := sqrt_pos.mpr hk
  let r := H/(2*√k)
  have hr : 0 < r := by dsimp [r]; positivity
  let f := {x : ℝ | r ≤ |x|}.indicator (fun x => 1/|x|^3)
  have hf := symmetric_inverseCube_integral hr
  let M := fun s : ℝ => s+(-log k)
  have hM : MeasurePreserving M volume volume := measurePreserving_add_right volume _
  have hmid (s : ℝ) : middleCapBiasEnvelope k C H s = (48*C/k)*f (M s) := by
    unfold middleCapBiasEnvelope f M
    simp only [← sub_eq_add_neg,indicator_apply,mem_ofPred_eq,r]
    split <;> ring
  have h₁ : Integrable (lowCapBiasEnvelope k C) volume :=
    (integrable_indicator_iff measurableSet_Iic).mpr ((integrableOn_exp_Iic _).const_mul _)
  have h₂ : Integrable (highCapBiasEnvelope k C) volume := by
    apply (integrable_indicator_iff measurableSet_Ici).mpr
    apply (integrableOn_Ici_iff_integrableOn_Ioi (by finiteness)).mpr
    exact (integrableOn_exp_neg_Ioi _).const_mul _
  have h₃ : Integrable (nearCapBiasEnvelope k ζ H) volume :=
    (integrable_indicator_iff measurableSet_Icc).mpr (integrableOn_const (by finiteness) (by finiteness))
  have h₄ : Integrable (middleCapBiasEnvelope k C H) volume := by
    have hfI : Integrable f volume := hf.1
    exact ((hM.integrable_comp_of_integrable hfI).const_mul (48*C/k)).congr
      (ae_of_all _ fun s => (hmid s).symm)
  have hi₁ : (∫ s, lowCapBiasEnvelope k C s) = 6*C/k := by
    change (∫ s, (Iic (log (k/2))).indicator (fun x => (12*C/k^2)*exp x) s) = _
    rw [integral_indicator measurableSet_Iic,integral_const_mul,integral_exp_Iic,
      exp_log (by positivity)]
    field_simp
    ring
  have hi₂ : (∫ s, highCapBiasEnvelope k C s) = 8*C/k := by
    change (∫ s, (Ici (log (2*k))).indicator (fun x => 16*C*exp (-x)) s) = _
    rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi,
      integral_const_mul,integral_exp_neg_Ioi,exp_neg,exp_log (by positivity)]
    field_simp
    ring
  have hi₃ : (∫ s, nearCapBiasEnvelope k ζ H s) = 4*H*√(2*ζ*k)/√k := by
    change (∫ s, (Icc (log k-2*H/√k) (log k+2*H/√k)).indicator (fun _ => √(2*ζ*k)) s) = _
    rw [integral_indicator measurableSet_Icc,setIntegral_const,smul_eq_mul,
      Real.volume_real_Icc_of_le (by linarith [show 0 ≤ 2*H/√k by positivity])]
    ring
  have hi₄ : (∫ s, middleCapBiasEnvelope k C H s) = 192*C/H^2 := by
    simp_rw [hmid]
    have mf : Measurable f := (measurable_const.div ((continuous_abs.measurable).pow_const 3)).indicator
      (measurableSet_le measurable_const continuous_abs.measurable)
    have hChange : (∫ s, f (M s)) = ∫ s, f s := by
      rw [← integral_map hM.aemeasurable mf.aestronglyMeasurable,hM.map_eq]
    rw [integral_const_mul,hChange,hf.2]
    dsimp only [r]
    rw [div_pow,mul_pow,sq_sqrt hk.le]
    field_simp
    ring
  unfold capBiasLogEnvelope
  refine ⟨((h₁.add h₂).add h₃).add h₄,?_⟩
  show (∫ s, (((lowCapBiasEnvelope k C + highCapBiasEnvelope k C) +
    nearCapBiasEnvelope k ζ H) + middleCapBiasEnvelope k C H) s) = _
  rw [integral_add' ((h₁.add h₂).add h₃) h₄]
  rw [show (∫ s, ((lowCapBiasEnvelope k C + highCapBiasEnvelope k C) + nearCapBiasEnvelope k ζ H) s) =
      ((∫ s, lowCapBiasEnvelope k C s) + (∫ s, highCapBiasEnvelope k C s)) +
        (∫ s, nearCapBiasEnvelope k ζ H s) from (integral_add' (h₁.add h₂) h₃).trans
          (congrArg (fun x => x + (∫ s, nearCapBiasEnvelope k ζ H s)) (integral_add' h₁ h₂)),hi₁,hi₂,hi₃,hi₄]
  ring

end Search
end
end V8.RealModel

