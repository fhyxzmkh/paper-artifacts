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

theorem fixedPilot_blockTailError_meas (pilot : Reports c.pilotCount) {A : Set ℝ}
    (mA : MeasurableSet A) (b : Fin c.blocks) :
    Measurable (fun w : c.seedPoint × Reports c.searchCount =>
      c.blockTailError A b (c.appendPilot pilot w)) := by
  simp_rw [c.fixedPilot_blockTailError]
  have mp : Measurable (c.localTailData b) := Measurable.prodMk
    ((Measurable.of_eval fun i => measurable_pi_apply (c.blockReportEmbedding b i)).comp measurable_snd)
    ((Measurable.of_eval fun i => measurable_pi_apply (c.blockCoinEmbedding b i)).comp measurable_fst)
  exact (Search.blockCountError_meas c.blockPath (c.blockProb_meas (c.pilotAverage pilot)) mA).comp mp

theorem fixedPilot_blockTailError_abs (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (pilot : Reports c.pilotCount) (A : Set ℝ) (b : Fin c.blocks)
    (w : c.seedPoint × Reports c.searchCount) :
    |c.blockTailError A b (c.appendPilot pilot w)| ≤ (c.blockSize:ℝ)^3 := by
  rw [c.fixedPilot_blockTailError]
  let y := (c.localTailData b w).1
  let s := (c.localTailData b w).2
  have hb : (1:ℝ) ≤ c.blockSize := by
    exact_mod_cast (show 0 < c.blockSize by unfold blockSize; positivity)
  have h := Search.count_error_abs_le c.blockPath
    (c.blockProb_mem (c.pilotAverage pilot) y) s (fun i => decide (y i ∈ A)) hb
    (c.blockPath_inverse_bound ht hD (c.pilotAverage pilot) y)
  simpa only [Search.blockCountError,decide_eq_true_eq,pow_succ,mul_comm] using h

def fixedPilot_totalError (pilot : Reports c.pilotCount) (A : Set ℝ)
    (w : c.seedPoint × Reports c.searchCount) : ℝ :=
  c.idealTailCount A (c.appendPilot pilot w)-c.rawTailCount A (c.appendPilot pilot w)

theorem fixedPilot_totalError_meas (pilot : Reports c.pilotCount) {A : Set ℝ} (mA : MeasurableSet A) :
    Measurable (c.fixedPilot_totalError pilot A) := by
  unfold fixedPilot_totalError
  simp_rw [c.idealTailCount_error]
  exact Finset.measurable_fun_sum _ (fun i _ => c.fixedPilot_blockTailError_meas pilot mA i)

theorem fixedPilot_totalError_moments {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ D₀ T : ℝ, 16384 ≤ D₀ ∧ 128 ≤ T ∧
      ∀ c : TreeSearchParameters, D₀ ≤ c.divisor → T ≤ c.t →
      ∀ {μ ε v : ℝ} {P : Measure ℝ}, InBand μ ε P → μ ∈ Icc (-1:ℝ) 1 → ε ∈ Ioc (0:ℝ) (1/2) →
      ∀ (pilot : Reports c.pilotCount), |c.pilotAverage pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) →
      Search.treeBaseTail c.t ≤ v → ∀ {A : Set ℝ}, A = Ioi v ∨ A = Iio (-v) →
      let ν := (uniformSample c.labelCount).prod (copies P c.searchCount)
      let L := c.searchCount*P.real A
      let E := c.fixedPilot_totalError pilot A
      (∫ w, E w ∂ν) = 0 ∧
        (∫ w, (E w)^2 ∂ν) ≤ ζ*L ∧
        (∫ w, (E w)^4 ∂ν) ≤ ζ*L+3*(ζ*L)^2 := by
  obtain ⟨D₀,T,hD,hT,hm⟩ := fixedPilot_tailError_moment_small hζ
  refine ⟨D₀,T,hD,hT,?_⟩
  intro c hDc hTc μ ε v P hp hμ he pilot hgood hv A hA ν L E
  let _ := hp.1
  let F := fun b (w : c.seedPoint × Reports c.searchCount) =>
    c.blockTailError A b (c.appendPilot pilot w)
  have ht : 1 ≤ c.t := by linarith only [hT,hTc]
  have hd := hD.trans hDc
  have mA : MeasurableSet A := hA.elim (fun h => h ▸ measurableSet_Ioi)
    (fun h => h ▸ measurableSet_Iio)
  have mF (b : Fin c.blocks) : Measurable (F b) := c.fixedPilot_blockTailError_meas pilot mA b
  have hFInd : iIndepFun F ν := c.fixedPilot_tailError_iIndep P pilot mA
  have hb (b : Fin c.blocks) (w : c.seedPoint × Reports c.searchCount) :
      |F b w| ≤ (c.blockSize:ℝ)^3 := c.fixedPilot_blockTailError_abs ht hd pilot A b w
  have hmean (b : Fin c.blocks) : (∫ w, F b w ∂ν) = 0 :=
    c.fixedPilot_tailError_mean P ht hd pilot mA b
  have hpoint (w : c.seedPoint × Reports c.searchCount) : E w = ∑ b, F b w :=
    c.idealTailCount_error A (c.appendPilot pilot w)
  have hint (b : Fin c.blocks) : Integrable (F b) ν :=
    Integrable.of_bound (mF b).aestronglyMeasurable _ (ae_of_all _ fun w => by
      simpa only [Real.norm_eq_abs] using hb b w)
  have hpB : (c.blocks:ℝ)*(c.blockSize:ℝ) ≤ c.searchCount := by
    exact_mod_cast Nat.div_mul_le_self c.searchCount c.blockSize
  have hs (m : ℕ) (hm' : m = 2 ∨ m = 4) :
      (∑ b, ∫ w, (F b w)^m ∂ν) ≤ ζ*L := by
    have hbound := hm c hDc hTc hp hμ he pilot hgood hv hm' hA
    calc
      _ ≤ ∑ _b : Fin c.blocks, ζ*((c.blockSize:ℝ)*P.real A) :=
        Finset.sum_le_sum (fun i _ => hbound i)
      _ = (ζ*P.real A)*((c.blocks:ℝ)*c.blockSize) := by
        simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
        ring
      _ ≤ (ζ*P.real A)*(c.searchCount:ℝ) :=
        mul_le_mul_of_nonneg_left hpB (mul_nonneg hζ.le measureReal_nonneg)
      _ = ζ*L := by
        unfold L
        ring
  refine ⟨?_,?_,?_⟩
  · simp_rw [hpoint]
    rw [integral_finsetSum _ (fun i _ => hint i)]
    simp only [hmean,Finset.sum_const_zero]
  · simp_rw [hpoint]
    rw [Search.bounded_centered_second Finset.univ mF hFInd hb hmean]
    exact hs 2 (Or.inl rfl)
  · simp_rw [hpoint]
    apply (Search.fourth_sum_centered_le Finset.univ mF hFInd hb hmean).trans
    have hs0 : 0 ≤ ∑ b, ∫ w, (F b w)^2 ∂ν :=
      Finset.sum_nonneg (fun _ _ => integral_nonneg (fun _ => sq_nonneg _))
    have hm2 := pow_le_pow_left₀ hs0 (hs 2 (Or.inl rfl)) 2
    exact add_le_add (hs 4 (Or.inr rfl)) (mul_le_mul_of_nonneg_left hm2 (by norm_num))

end TreeSearchParameters
end
end V8.RealModel

