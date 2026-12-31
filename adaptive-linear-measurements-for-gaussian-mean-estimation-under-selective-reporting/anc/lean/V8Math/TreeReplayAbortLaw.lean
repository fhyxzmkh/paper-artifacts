import V8Math.TreeReplayPilotCost

open MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

private theorem real_prod_le_good_add {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    (μ : Measure X) (ν : Measure Y) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (A : Set (X × Y)) (G : Set Y) (mA : MeasurableSet A) (mG : MeasurableSet G)
    {k : ℝ} (hk : 0 ≤ k)
    (h : ∀ y ∈ G, μ.real ((fun x => (x,y)) ⁻¹' A) ≤ k) :
    (μ.prod ν).real A ≤ k+ν.real Gᶜ := by
  let B := A ∩ Prod.snd ⁻¹' G
  let C : Set (X × Y) := Prod.snd ⁻¹' Gᶜ
  have hs : A ⊆ B ∪ C := by
    intro p hp
    by_cases hg : p.2 ∈ G
    · exact Or.inl ⟨hp,hg⟩
    · exact Or.inr hg
  have hB : μ.prod ν B ≤ ENNReal.ofReal k := by
    rw [Measure.prod_apply_symm (mA.inter (measurable_snd mG))]
    calc
      _ ≤ ∫⁻ _ : Y, ENNReal.ofReal k ∂ν := by
        apply lintegral_mono
        intro y
        change μ ((fun x : X => (x,y)) ⁻¹' B) ≤ ENNReal.ofReal k
        by_cases hg : y ∈ G
        · have he : (fun x : X => (x,y)) ⁻¹' B = (fun x : X => (x,y)) ⁻¹' A := by
            ext x
            change ((x,y) ∈ A ∧ y ∈ G) ↔ (x,y) ∈ A
            simp only [hg,and_true]
          rw [he,← ENNReal.ofReal_toReal (measure_ne_top _ _)]
          exact ENNReal.ofReal_le_ofReal (h y hg)
        · have he : (fun x : X => (x,y)) ⁻¹' B = ∅ := by
            ext x
            change ((x,y) ∈ A ∧ y ∈ G) ↔ False
            simp only [hg,and_false]
          rw [he,measure_empty]
          exact zero_le
      _ = _ := by simp
  have hC : μ.prod ν C = ν Gᶜ := by
    have hmap := congrArg (fun m : Measure Y => m Gᶜ) (measurePreserving_snd (μ := μ) (ν := ν)).map_eq
    change (μ.prod ν).map Prod.snd Gᶜ = ν Gᶜ at hmap
    rw [Measure.map_apply measurable_snd mG.compl] at hmap
    exact hmap
  have hh : μ.prod ν A ≤ ENNReal.ofReal k+ν Gᶜ :=
    (measure_mono hs).trans ((measure_union_le B C).trans (add_le_add hB hC.le))
  have ht := ENNReal.toReal_mono (ENNReal.add_ne_top.mpr ⟨ENNReal.ofReal_ne_top,measure_ne_top _ _⟩) hh
  rw [ENNReal.toReal_add ENNReal.ofReal_ne_top (measure_ne_top _ _),ENNReal.toReal_ofReal hk] at ht
  exact ht

private theorem append_reports_law (P : Measure ℝ) [IsProbabilityMeasure P] (n p : ℕ) :
    MeasurePreserving (fun w : Reports n × Reports p =>
      (Fin.addCases (motive := fun _ => ℝ) w.1 w.2))
      ((copies P n).prod (copies P p)) (copies P (n+p)) := by
  let e : Fin n ⊕ Fin p ≃ Fin (n+p) := finSumFinEquiv
  have hp := measurePreserving_sumPiEquivProdPi_symm
    (X := fun _ : Fin n ⊕ Fin p => ℝ) (fun _ => P)
  have hc := measurePreserving_piCongrLeft
    (α := fun _ : Fin (n+p) => ℝ) (fun _ => P) e
  let f := (MeasurableEquiv.piCongrLeft (fun _ : Fin (n+p) => ℝ) e) ∘
    (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin n ⊕ Fin p => ℝ)).symm
  have hf : MeasurePreserving f ((copies P n).prod (copies P p)) (copies P (n+p)) := hc.comp hp
  have he : f = fun w => Fin.addCases (motive := fun _ => ℝ) w.1 w.2 := by
    funext w i
    refine Fin.addCases (fun j => ?_) (fun j => ?_) i
    · have hh : e (Sum.inl j) = Fin.castAdd p j := finSumFinEquiv_apply_left j
      rw [← hh]
      unfold f
      rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
      change w.1 j = _
      rw [hh,Fin.addCases_left]
    · have hh : e (Sum.inr j) = Fin.natAdd n j := finSumFinEquiv_apply_right j
      rw [← hh]
      unfold f
      rw [Function.comp_apply,MeasurableEquiv.piCongrLeft_apply_apply]
      change w.2 j = _
      rw [hh,Fin.addCases_right]
  exact he ▸ hf

variable (c : TreeSearchParameters)

theorem appendPilot_joint_law (P : Measure ℝ) [IsProbabilityMeasure P] :
    MeasurePreserving (fun w : (c.seedPoint × Reports c.searchCount) × Reports c.pilotCount =>
      c.appendPilot w.2 w.1)
      (((uniformSample c.labelCount).prod (copies P c.searchCount)).prod (copies P c.pilotCount))
      ((uniformSample c.labelCount).prod (copies P c.totalReports)) := by
  exact ((MeasurePreserving.id (uniformSample c.labelCount)).prod
    (append_reports_law P c.searchCount c.pilotCount)).comp
      (measurePreserving_prodAssoc (uniformSample c.labelCount) (copies P c.searchCount) (copies P c.pilotCount))

theorem actualState_meas (j : ℕ) : Measurable (c.actualState j) :=
  (c.program.replay_meas j).comp
    (measurable_fst.prodMk (c.program.linearPolicy (c.feedback+1)).record_meas)

theorem abortEvent_meas : MeasurableSet {w : c.actualInput |
    (c.actualState (c.feedback+1) w).stopped = true} :=
  measurableSet_eq_fun
    (measurable_snd.comp (measurable_snd.comp (measurable_snd.comp (c.actualState_meas _))))
    measurable_const

theorem actual_abort_probability {μ ε : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (ht : 1 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (hB : 0 < c.blocks)
    (hpcount : c.pilotCount = ⌈(c.searchCount:ℝ)/c.t^2⌉₊)
    (hextra : (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2) :
    ((uniformSample c.labelCount).prod (copies P c.totalReports)).real
      {w | (c.actualState (c.feedback+1) w).stopped = true} ≤
      (4*(c.blockSize:ℝ)^2)/(9*c.blocks)+2*Real.exp (-(c.searchCount:ℝ)/(2304*c.t^4)) := by
  let _ := hp.1
  let ν := (uniformSample c.labelCount).prod (copies P c.searchCount)
  let pLaw := copies P c.pilotCount
  let A := {w : c.actualInput | (c.actualState (c.feedback+1) w).stopped = true}
  let J := fun w : (c.seedPoint × Reports c.searchCount) × Reports c.pilotCount =>
    c.appendPilot w.2 w.1
  let G := {y : Reports c.pilotCount | |c.pilotAverage y-(∫ x, x ∂P)| ≤ 1/(16*c.t)}
  have mG : MeasurableSet G := by
    have h : Measurable (fun y : Reports c.pilotCount => c.pilotAverage y) := grandAverage_meas _
    have hm : Measurable (fun y : Reports c.pilotCount => |c.pilotAverage y-(∫ x, x ∂P)|) :=
      (continuous_id.abs.measurable : Measurable (fun x : ℝ => |x|)).comp (h.sub_const _)
    exact measurableSet_le hm measurable_const
  have hJ := c.appendPilot_joint_law P
  have hmap := hJ.map_eq
  change (ν.prod pLaw).map J = _ at hmap
  rw [Measure.real_def,← hmap,Measure.map_apply hJ.measurable c.abortEvent_meas]
  change (ν.prod pLaw).real (J ⁻¹' A) ≤ _
  have hm : MeasurableSet (J ⁻¹' A) := hJ.measurable c.abortEvent_meas
  have hh := real_prod_le_good_add ν pLaw (J ⁻¹' A) G hm mG
    (show 0 ≤ (4*(c.blockSize:ℝ)^2)/(9*c.blocks) by positivity)
    (fun pilot hgood => c.goodPilot_abort_probability hp he ht hD hB pilot hgood hextra)
  apply hh.trans
  refine add_le_add le_rfl ?_
  have hbad : Gᶜ = {y : Reports c.pilotCount |
      1/(16*c.t) < |grandAverage y-(∫ x, x ∂P)|} := by
    ext y
    change (¬|c.pilotAverage y-(∫ x, x ∂P)| ≤ 1/(16*c.t)) ↔ _
    exact not_le
  have hn : 0 < c.searchCount := Nat.pos_of_ne_zero (by
    intro h0
    have h : c.blocks = 0 := by
      change c.searchCount/c.blockSize = 0
      rw [h0,Nat.zero_div]
    omega)
  rw [hbad]
  change (copies P c.pilotCount).real _ ≤ _
  rw [hpcount]
  exact Search.rounded_pilot_failure_probability hp he hn (by linarith)

end TreeSearchParameters
end
end V8.RealModel

