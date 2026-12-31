import V8Math.SiteSplit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε μ : ℝ}

theorem site_pilot (hp : PilotBand n ε) (μ : ℝ) (y : CapSite n → ℝ) :
    capBiasUnit*ε*pilotZ n ε (capInputs μ y).1 = samplePilot y-μ := by
  change capBiasUnit*ε*(∑ i : Fin n, pilotCoeff n ε*(y (Sum.inl i)-μ)) = _
  rw [← Finset.mul_sum,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have hn := hp.npos
  have he := hp.pos
  have hb := biasUnit_pos
  unfold samplePilot pilotCoeff
  field_simp

theorem site_block (hp : PilotBand n ε) (μ : ℝ) (y : CapSite n → ℝ) (j : Fin 8) :
    blockT y j =
    shiftedGroup (capBiasUnit*ε*pilotZ n ε (capInputs μ y).1) ((capInputs μ y).2 j) := by
  have h (i : Fin 3) : blockZ y j i =
      pairRead (fun b => y (.inr (j,i,b))-μ)-√2*(samplePilot y-μ) := by
    unfold blockZ samplePair centeredPair pairRead rawPair
    rw [show √2*(samplePilot y-μ) = 2/√2*(samplePilot y-μ) by rw [two_div_root]]
    ring
  rw [site_pilot hp,shiftedGroup,groupT_actual,h,h,h]
  rfl

def splitEstimate (n : ℕ) (ε μ : ℝ) (p : SplitData n) :=
  μ+capBiasUnit*ε*eightError ε (pilotZ n ε p.1) p.2

theorem site_estimate (hp : PilotBand n ε) (μ : ℝ) (y : CapSite n → ℝ) :
    capStatistic ε y = splitEstimate n ε μ (capInputs μ y) := by
  let s := ∑ j, shiftedGroup (capBiasUnit*ε*pilotZ n ε (capInputs μ y).1) ((capInputs μ y).2 j)
  simp only [capStatistic,splitEstimate,eightError,site_block hp μ]
  change samplePilot y + capBiasUnit*ε^2*s =
    μ+capBiasUnit*ε*(pilotZ n ε (capInputs μ y).1+ε*s)
  rw [mul_add (capBiasUnit*ε),site_pilot hp]
  ring

def splitLoss (n : ℕ) (ε μ : ℝ) (p : SplitData n) :=
  (clipLocation (splitEstimate n ε μ p)-μ)^2

theorem splitLoss_meas (n : ℕ) (ε μ : ℝ) : Measurable (splitLoss n ε μ) := by
  have hv := (eightError_meas ε).comp (((pilotZ_meas n ε).comp
    (measurable_fst (β := Fin 8 → Group3))).prodMk measurable_snd)
  have hm : Measurable (splitEstimate n ε μ) := measurable_const.add (hv.const_mul _)
  exact ((measurable_const.max (hm.min measurable_const)).sub_const μ).pow_const _

theorem splitLoss_le (hμ : μ ∈ Icc (-1:ℝ) 1) (ε : ℝ) (p : SplitData n) :
    splitLoss n ε μ p ≤ 4 := by
  have h := clipLocation_mem (splitEstimate n ε μ p)
  unfold splitLoss
  nlinarith [h.1,h.2,hμ.1,hμ.2]

theorem splitLoss_unclipped (hμ : μ ∈ Icc (-1:ℝ) 1) (ε : ℝ) (p : SplitData n) :
    splitLoss n ε μ p ≤ capSquare ε*eightError ε (pilotZ n ε p.1) p.2^2 := by
  refine (clipLocation_sq hμ (splitEstimate n ε μ p)).trans ?_
  rw [splitEstimate,add_sub_cancel_left,mul_pow,mul_pow,capSquare]

end
end V8.RealModel
