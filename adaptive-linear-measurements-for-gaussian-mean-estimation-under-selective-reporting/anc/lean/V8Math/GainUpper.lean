import V8Math.GainPlanRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n k j N m : ℕ} {ε q I D : ℝ}

theorem GainRule.allowed (d : GainRule) (n k j : ℕ) (ε : ℝ) (S : Type) [MeasurableSpace S]
    {b : Bool} (hb : b = false → k = 0) : AllowedPlan noConstraint b (d.plan n k j ε S) := by
  refine ⟨fun _ => trivial,?_⟩
  intro h
  have hk := hb h
  subst k
  intro s a
  funext l
  cases l with
  | inl _ => rfl
  | inr i => exact Fin.elim0 i

theorem gain_minimax_reduce (d : GainRule) (hn : N = n+3*k+j) (hm : m = 1+2*k+j)
    {b : Bool} (hb : b = false → k = 0) (he : 0 ≤ ε) {U : ℝ}
    (hu : ∀ μ ∈ Icc (-1:ℝ) 1, ∀ P, InBand μ ε P →
      (∫ z, (planOutput (d.plan n k j ε noSeed.space) z-μ)^2
        ∂planLaw (GainSite n k j) noSeed P) ≤ U) :
    linearMinimax (noConstraint (I := Fin N) (K := Fin m)) b ε ≤ U := by
  let e : Fin N ≃ GainSite n k j := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,gain_site_card,hn])
  let u : Fin m ≃ GainSlot k j := Fintype.equivOfCardEq (by
    rw [Fintype.card_fin,gain_slot_card,hm])
  rw [rename_minimax (C := noConstraint) (D := noConstraint) e u (fun _ => Iff.rfl)]
  exact linearMinimax_le_of_all (seed := noSeed) (d.allowed n k j ε noSeed.space hb) he hu

theorem gain_upper (hp : GainRegime n ε) (a : GainAllocation ε k j q I D)
    (hn : N = n+3*k+j) (hm : m = 1+2*k+j) :
    twoBatchMinimax N m ε/(capBiasUnit*ε)^2 ≤ gainUpper n ε q I D := by
  have he := hp.pos
  have hb := biasUnit_pos
  rw [div_le_iff₀ (by positivity),mul_comm (gainUpper _ _ _ _ _)]
  exact gain_minimax_reduce signRule hn hm (by simp) he.le
    (fun _ hμ _ hP => gain_plan_risk noSeed hp a hμ hP)

theorem gain_fixed_upper (hp : GainRegime n ε) (hn : N = n+j) (hm : m = 1+j) :
    fixedMinimax N m ε/(capBiasUnit*ε)^2 ≤ gainUpper n ε (j*ε^2) signVariance 1 := by
  have he := hp.pos
  have hb := biasUnit_pos
  rw [div_le_iff₀ (by positivity),mul_comm (gainUpper _ _ _ _ _)]
  exact gain_minimax_reduce signRule (k := 0) (j := j) (n := n) (by omega) (by omega)
    (fun _ => rfl) he.le (fun _ hμ _ hP => gain_plan_risk noSeed hp (.fixed j) hμ hP)

end
end V8.RealModel
