import V8Math.MillEstimate
import V8Math.GainSubset

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N n k : ℕ} {P : Measure ℝ} {μ : ℝ}

theorem mill_plan_transfer (hp : MillPilot n) (seed : QuerySeed)
    (hμ : μ ∈ Icc (-1:ℝ) 1) (hP : InBand μ 0.012 P)
    {U : ℝ} (hu : ∀ h, BandShape h →
      (∫ x, millTrial n k x ∂gainInputLaw n k 0 0.012 h) ≤ U) :
    (∫ z, (planOutput (millRule.plan n k 0 0.012 seed.space) z-μ)^2
      ∂planLaw (GainSite n k 0) seed P) ≤ millUnit^2*U := by
  let _ := hP.1
  obtain ⟨h,hh,hm⟩ := hP.center_shape (by norm_num) (by norm_num)
  let _ := hh.prob mill_band
  have hi := (millTrial_bound n k).integrable (millTrial_meas n k) (μ := gainInputLaw n k 0 0.012 h)
  have hf : MeasurePreserving (fun z : seed.space × (GainSite n k 0 → ℝ) => gainInputs μ z.2)
      (planLaw (GainSite n k 0) seed P) (gainInputLaw n k 0 0.012 h) :=
    (gainInputs_law hm n k 0).comp (measurePreserving_snd (μ := seed.law))
  have hj : Integrable (fun z => millTrial n k (gainInputs μ z.2)) (planLaw (GainSite n k 0) seed P) :=
    hf.integrable_comp_of_integrable hi
  apply le_trans _ (mul_le_mul_of_nonneg_left (hu h hh) (sq_nonneg _))
  rw [preserved_integral hf (millTrial_meas n k),← integral_const_mul]
  exact integral_mono (planLoss_integrable seed _ hμ _) (hj.const_mul _) (mill_plan_clipping hμ hp seed)

theorem mill_subset_transfer (hN : 1000000 ≤ N) (hk : k ≤ 100)
    {U : ℝ} (hu : ∀ h, BandShape h →
      (∫ x, millTrial (N-3*k) k x ∂gainInputLaw (N-3*k) k 0 0.012 h) ≤ U) :
    subsetMinimax N (2*k+1) 2 0.012/millUnit^2 ≤ U := by
  let e : Fin N ≃ GainSite (N-3*k) k 0 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,gain_site_card];omega)
  let u : Fin (2*k+1) ≃ GainSlot k 0 := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,gain_slot_card];omega)
  have hh := subset_two_le noSeed _
    (subset_rename e u (millRule.subsets (N-3*k) k 0 0.012 noSeed.space)) 0.012
  rw [rename_losses] at hh
  rw [div_le_iff₀ (sq_pos_of_pos millUnit_pos),mul_comm U]
  apply hh.trans
  apply csSup_le (planLosses_nonempty _ _ (by norm_num))
  rintro _ ⟨μ,hμ,P,hP,rfl⟩
  exact mill_plan_transfer (mill_pilot_size hN hk) noSeed hμ hP hu

end
end V8.RealModel
