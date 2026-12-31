import V8Math.BatchTwo
import V8Math.PaperGainLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m n k j : ℕ} {ε q I D : ℝ}

theorem gain_subset_upper (hp : GainRegime n ε) (a : GainAllocation ε k j q I D)
    (hn : N = n+3*k+j) (hm : m = 1+2*k+j) :
    subsetMinimax N m 2 ε/(capBiasUnit*ε)^2 ≤ gainUpper n ε q I D := by
  let e : Fin N ≃ GainSite n k j := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,gain_site_card,hn])
  let u : Fin m ≃ GainSlot k j := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,gain_slot_card,hm])
  have hu := subset_two_le noSeed _ (subset_rename e u (signRule.subsets n k j ε noSeed.space)) ε
  rw [rename_losses] at hu
  have he := hp.pos
  have hb := biasUnit_pos
  rw [div_le_iff₀ (by positivity),mul_comm (gainUpper _ _ _ _ _)]
  apply hu.trans
  apply csSup_le (planLosses_nonempty _ _ he.le)
  rintro _ ⟨μ,hμ,P,hP,rfl⟩
  exact gain_plan_risk noSeed hp a hμ hP

open scoped Topology

theorem gain_subset_limit {ι : Type*} {F : Filter ι} [F.NeBot] {N m : ι → ℕ}
    {ε : ι → ℝ} {lam : ℝ} (hs : ∀ᶠ i in F, 3 ≤ m i) (hp : ∀ᶠ i in F, 0 < ε i)
    (he : Tendsto ε F (𝓝 0)) (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) (hl : lam ∈ Ioc (0:ℝ) 0.01) :
    limsup (fun i => subsetMinimax (N i) (m i) 2 (ε i)/(capBiasUnit*ε i)^2) F <
      1-signVariance*lam-0.0007*lam := by
  have ht := gain_envelope_limit hs hp he hn hm hl.1
  apply lt_of_le_of_lt _ (gain_strict_margin hl)
  rw [← ht.limsup_eq]
  have hx (i : ι) : 0 ≤ subsetMinimax (N i) (m i) 2 (ε i) :=
    (twoBatch_nonneg _ _ _).trans ((batch_two _ _ _).symm.trans_le (batch_le_subset _ _ _ _))
  refine limsup_le_limsup ?_ (isCoboundedUnder_le_of_le F (x := 0)
    (fun i => div_nonneg (hx i) (sq_nonneg _))) ht.isBoundedUnder_le
  filter_upwards [hs,gain_ready hs hp he hn hm] with i hi h
  obtain ⟨hk,_,hj,hq,_⟩ := gain_counts hi
  exact gain_subset_upper h.1 (.adaptive _ _ hk hj) h.2.1 hq

end
end V8.RealModel
