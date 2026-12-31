import V8Math.TreeReplayTailMoments
import V8Math.TreeFourth

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

attribute [local instance] Classical.propDecidable

variable (c : TreeSearchParameters)

theorem fixedPilot_rawTailCount (pilot : Reports c.pilotCount) (A : Set ℝ)
    (w : c.seedPoint × Reports c.searchCount) :
    c.rawTailCount A (c.appendPilot pilot w) = ∑ i : Fin c.searchCount, if w.2 i ∈ A then 1 else 0 := by
  unfold rawTailCount
  apply Finset.sum_congr rfl
  intro i _
  change (if Fin.addCases (motive := fun _ => ℝ) w.2 pilot (Fin.castAdd c.pilotCount i) ∈ A then 1
    else 0) = _
  rw [Fin.addCases_left]

theorem fixedPilot_rawTailCount_moments (P : Measure ℝ) [IsProbabilityMeasure P]
    (pilot : Reports c.pilotCount) {A : Set ℝ} (mA : MeasurableSet A) :
    let ν := (uniformSample c.labelCount).prod (copies P c.searchCount)
    let L : ℝ := c.searchCount*P.real A
    let Y := fun w : c.seedPoint × Reports c.searchCount => c.rawTailCount A (c.appendPilot pilot w)
    Integrable Y ν ∧
      (∫ w, Y w ∂ν) = L ∧
      Integrable (fun w => (Y w-L)^4) ν ∧
      (∫ w, (Y w-L)^4 ∂ν) ≤ L+3*L^2 := by
  intro ν L Y
  let p := P.real A
  let hit := fun x : ℝ => if x ∈ A then (1:ℝ) else 0
  let X := fun i (w : c.seedPoint × Reports c.searchCount) => hit (w.2 i)-p
  have h0 : 0 ≤ p := measureReal_nonneg
  have h1 : p ≤ 1 := (measureReal_mono (subset_univ A)).trans_eq probReal_univ
  have mHit : Measurable hit := Measurable.ite mA measurable_const measurable_const
  have hHitI : Integrable hit P := (integrable_const (1:ℝ)).indicator mA
  have hHitM : (∫ x, hit x ∂P) = p := by
    change (∫ x, A.indicator (fun _ => (1:ℝ)) x ∂P) = p
    rw [integral_indicator mA,setIntegral_const,smul_eq_mul,mul_one]
  have hEval (i : Fin c.searchCount) : MeasurePreserving (fun w : c.seedPoint × Reports c.searchCount =>
      w.2 i) ν P :=
    (measurePreserving_eval (μ := fun _ : Fin c.searchCount => P) i).comp measurePreserving_snd
  have hInt (i : Fin c.searchCount) {f : ℝ → ℝ} (hf : Measurable f) :
      (∫ w : c.seedPoint × Reports c.searchCount, f (w.2 i) ∂ν) = ∫ x, f x ∂P := by
    have hm := integral_map (μ := ν) (hEval i).measurable.aemeasurable hf.aestronglyMeasurable
    rw [(hEval i).map_eq] at hm
    exact hm.symm
  have hIntHit (i : Fin c.searchCount) : Integrable (fun w : c.seedPoint × Reports c.searchCount =>
      hit (w.2 i)) ν := (hEval i).integrable_comp_of_integrable hHitI
  have hIntI (i : Fin c.searchCount) :
      (∫ w : c.seedPoint × Reports c.searchCount, hit (w.2 i) ∂ν) = p :=
    (hInt i mHit).trans hHitM
  have hm (i : Fin c.searchCount) : Measurable (X i) :=
    (mHit.comp (hEval i).measurable).sub_const _
  have hb (i : Fin c.searchCount) (w : c.seedPoint × Reports c.searchCount) : |X i w| ≤ 1 := by
    unfold X hit
    split
    · rw [abs_of_nonneg (sub_nonneg.mpr h1)]
      linarith
    · rw [abs_of_nonpos (sub_nonpos.mpr h0)]
      linarith
  have hind : iIndepFun X ν := by
    let Z := fun i (y : Reports c.searchCount) => hit (y i)-p
    have mZ (i : Fin c.searchCount) : Measurable (Z i) :=
      (mHit.comp (measurable_pi_apply i)).sub_const _
    have hi : iIndepFun Z (copies P c.searchCount) :=
      iIndepFun_pi (X := fun _ x => hit x-p) (fun _ => (mHit.sub_const _).aemeasurable)
    exact iIndepFun_pullback (measurePreserving_snd (μ := uniformSample c.labelCount)
      (ν := copies P c.searchCount)) mZ hi
  have hX0 (i : Fin c.searchCount) : (∫ w, X i w ∂ν) = 0 := by
    unfold X
    rw [integral_sub (hIntHit i) (integrable_const _),hIntI,integral_const,probReal_univ,one_smul,sub_self]
  have hX2 (i : Fin c.searchCount) : (∫ w, (X i w)^2 ∂ν) ≤ p := by
    have hpoint (w : c.seedPoint × Reports c.searchCount) :
        (X i w)^2 = (1-2*p)*hit (w.2 i)+p^2 := by
      unfold X hit
      split <;> ring
    simp_rw [hpoint]
    rw [integral_add ((hIntHit i).const_mul _) (integrable_const _),integral_const_mul,hIntI,
      integral_const,probReal_univ,one_smul]
    nlinarith only [sq_nonneg p]
  have hPow (i : Fin c.searchCount) (m : ℕ) : Integrable (fun w => (X i w)^m) ν := by
    apply Integrable.of_bound ((hm i).pow_const m).aestronglyMeasurable (1:ℝ)
    apply ae_of_all
    intro w
    simpa only [Real.norm_eq_abs,abs_pow,one_pow] using
      pow_le_pow_left₀ (abs_nonneg (X i w)) (hb i w) m
  have hX4 (i : Fin c.searchCount) : (∫ w, (X i w)^4 ∂ν) ≤ p := by
    refine (integral_mono (hPow i 4) (hPow i 2) (fun w => ?_)).trans (hX2 i)
    have ha : (X i w)^2 ≤ 1 := by
      simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg (X i w)) (hb i w) 2
    nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (sq_nonneg (X i w))]
  have hY (w : c.seedPoint × Reports c.searchCount) : Y w = ∑ i, hit (w.2 i) :=
    c.fixedPilot_rawTailCount pilot A w
  have hE (w : c.seedPoint × Reports c.searchCount) : Y w-L = ∑ i, X i w := by
    rw [hY]
    unfold X
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have hM : Measurable (fun w => Y w-L) := by
    simp_rw [hE]
    exact Finset.measurable_fun_sum _ (fun i _ => hm i)
  have hBound (w : c.seedPoint × Reports c.searchCount) : |Y w-L| ≤ c.searchCount := by
    rw [hE]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hb i w)).trans_eq (by simp))
  refine ⟨?_,?_,?_,?_⟩
  · rw [show Y = fun w => ∑ i, hit (w.2 i) from funext hY]
    exact integrable_finsetSum _ (fun i _ => hIntHit i)
  · simp_rw [hY]
    rw [integral_finsetSum _ (fun i _ => hIntHit i)]
    simp only [hIntI,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,L,p]
  · apply Integrable.of_bound (hM.pow_const 4).aestronglyMeasurable ((c.searchCount:ℝ)^4)
    exact ae_of_all ν (fun w => by
      rw [Real.norm_eq_abs,abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (hBound w) 4)
  · simp_rw [hE]
    apply (Search.fourth_sum_centered_le Finset.univ hm hind hb hX0).trans
    have hs2 : (∑ i, ∫ w, (X i w)^2 ∂ν) ≤ L := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,L,p] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hX2 i)
    have hs4 : (∑ i, ∫ w, (X i w)^4 ∂ν) ≤ L := by
      simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,L,p] using
        Finset.sum_le_sum (s := Finset.univ) (fun i _ => hX4 i)
    have hs0 : 0 ≤ ∑ i, ∫ w, (X i w)^2 ∂ν :=
      Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    exact add_le_add hs4 (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hs0 hs2 2) (by norm_num))

end TreeSearchParameters
end
end V8.RealModel

