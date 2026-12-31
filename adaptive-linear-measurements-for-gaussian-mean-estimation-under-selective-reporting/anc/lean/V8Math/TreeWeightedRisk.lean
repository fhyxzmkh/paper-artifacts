import V8Math.TreeRiskPullback
import V8Math.TreeWeightedError

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace V8.RealModel
noncomputable section
namespace Search

theorem weighted_search_conditional_risk {A : Type} [MeasurableSpace A] (M : Measure A)
    [IsProbabilityMeasure M] {n : ℕ} {P : Measure ℝ} {μ ε t β ρ : ℝ}
    (z : Ranks.Zone n ε t) (hμ : μ ∈ Icc (-1:ℝ) 1) (hp : InBand μ ε P)
    {w : A × Reports n → Reports n}
    {Y : A × Reports n → ℝ} (mY : Measurable Y) (hInside : ∀ p, Y p ∈ Icc (-1:ℝ) 1)
    {bad : Set (A × Reports n)} (mbad : MeasurableSet bad)
    (hY : ∀ᵐ p ∂M.prod (copies P n), p ∉ bad →
      Y p = clipLocation (Ranks.weightedTailMidpoint (ranks t ε) (treeBaseTail t) (w p) p.2))
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hBase : let X := Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks t ε) (cutoff t ε n)
      MemLp X 2 (uniformSample n) ∧ |∫ u, X u ∂uniformSample n| ≤ radius ε/t ∧
      variance X (uniformSample n) ≤ 49/((ranks t ε:ℝ)*t^2))
    (hD : let D := fun p : A × Reports n =>
      Ranks.weightedTailMidpoint (ranks t ε) (treeBaseTail t) (w p) p.2-
      Ranks.weightedTailMidpoint (ranks t ε) (treeBaseTail t) (fun _ => 1) p.2
      MemLp D 2 (M.prod (copies P n)) ∧
      |∫ p, D p ∂M.prod (copies P n)| ≤ β/((ranks t ε:ℝ)*t) ∧
      √(∫ p, D p^2 ∂M.prod (copies P n)) ≤ ρ/(√(ranks t ε:ℝ)*t)) :
    (∫ p, (Y p-μ)^2 ∂M.prod (copies P n)) ≤
      (∫ u, (Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks t ε) (cutoff t ε n) u)^2
        ∂uniformSample n) +
      (4*β+28*ρ+2*ρ^2)*(radius ε^2/t^4) +
      4*(M.prod (copies P n)).real bad + 8*exp (-(ranks t ε:ℝ)/10) +
      8*exp (-(ranks t ε:ℝ)/4) := by
  let _ := hp.1
  let k := ranks t ε
  let τ := cutoff t ε n
  let ℓ := treeBaseTail t
  let V := uniformSample n
  let Q := M.prod (copies P n)
  let U := M.prod V
  let s : Reports n → Reports n := Ranks.coupledReports P μ
  let J := fun p : A × Reports n => (p.1,s p.2)
  let X : Reports n → ℝ := Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) k τ
  let D := fun p : A × Reports n => Ranks.weightedTailMidpoint k ℓ (w p) p.2-
    Ranks.weightedTailMidpoint k ℓ (fun _ => 1) p.2
  let X' := X ∘ (Prod.snd : A × Reports n → Reports n)
  let D' := D ∘ J
  have he : ε < 1 := by linarith [z.sel.2]
  have hs : MeasurePreserving s V (copies P n) := Ranks.coupledReports_law (n:=n) hp he
  have hJ : MeasurePreserving J U Q := (MeasurePreserving.id M).prod hs
  have hV : MeasurePreserving (Prod.snd : A × Reports n → Reports n) U V := measurePreserving_snd (μ:=M) (ν:=V)
  have hXlp₀ : MemLp X 2 V := hBase.1
  have hDlp₀ : MemLp D 2 Q := hD.1
  have hXLp : MemLp X' 2 U := hXlp₀.comp_measurePreserving hV
  have hDLp : MemLp D' 2 U := hDlp₀.comp_measurePreserving hJ
  have hCorr : (∫ p, (X' p+D' p)^2 ∂U) ≤
      (∫ u, X u^2 ∂V)+(4*β+28*ρ+2*ρ^2)*(radius ε^2/t^4) :=
    pullback_zone_correction (X:=X) (D:=D) z hV hJ hXlp₀ hDlp₀ hβ hρ
      hBase.2.1 hBase.2.2 hD.2.1 hD.2.2
  let S := {y : Reports n |
      Ranks.upperCount y ℓ < k ∨ Ranks.upperCount (fun i => -y i) ℓ < k}
  let B := (Ranks.uncappedEvent n k τ)ᶜ
  let G := (J ⁻¹' bad ∪ ((fun p => (J p).2) ⁻¹' S ∪ Prod.snd ⁻¹' B))ᶜ
  have mS : MeasurableSet S := (count_shortage_meas measurable_id ℓ k).union
    (count_shortage_meas measurable_neg ℓ k)
  have mB : MeasurableSet B := (Ranks.uncappedEvent_meas _ _ _).compl
  have mG : MeasurableSet G := ((mbad.preimage hJ.measurable).union
    ((mS.preimage (measurable_snd.comp hJ.measurable)).union (mB.preimage measurable_snd))).compl
  have hShort : MeasurePreserving (fun p => (J p).2) U (copies P n) :=
    (measurePreserving_snd (μ:=M) (ν:=copies P n)).comp hJ
  have hBad : U.real Gᶜ ≤ Q.real bad+2*exp (-(k:ℝ)/10)+2*exp (-(k:ℝ)/4) := by
    change U.real (J ⁻¹' bad ∪ ((fun p => (J p).2) ⁻¹' S ∪ Prod.snd ⁻¹' B))ᶜᶜ ≤ _
    rw [compl_compl]
    apply (measureReal_union_le _ _).trans
    have hU := measureReal_union_le (μ:=U) ((fun p => (J p).2) ⁻¹' S) (Prod.snd ⁻¹' B)
    rw [hShort.measureReal_preimage mS.nullMeasurableSet,hV.measureReal_preimage mB.nullMeasurableSet] at hU
    rw [hJ.measureReal_preimage mbad.nullMeasurableSet]
    exact (add_le_add le_rfl (hU.trans
      (add_le_add (both_shortages z hμ hp) z.uncappedEvent_compl_tail))).trans_eq (by ring)
  have hG : ∀ᵐ p ∂U, p ∈ G → Y (J p) = clipLocation (X' p+D' p+μ) := by
    filter_upwards [hJ.quasiMeasurePreserving.ae hY,hV.quasiMeasurePreserving.ae (Ranks.sample_interior n)] with p hy hu hg
    have hgood : J p ∉ bad ∧ (J p).2 ∉ S ∧ p.2 ∉ B := by
      simpa only [G,mem_compl_iff,mem_union,mem_preimage,not_or] using hg
    have hB : p.2 ∈ Ranks.uncappedEvent n k τ := by simpa only [B,mem_compl_iff,not_not] using hgood.2.2
    have hSc : k ≤ Ranks.upperCount (J p).2 ℓ ∧
        k ≤ Ranks.upperCount (fun i => -(J p).2 i) ℓ := by
      simpa only [S,mem_ofPred_eq,not_or,not_lt] using hgood.2.1
    have hNear : Ranks.rawTailMidpoint k (J p).2 = X' p+μ :=
      coupled_rawTail_eq z hp hu hB
    rw [hy hgood.1]
    congr 1
    dsimp only [D',D,Function.comp_apply]
    rw [Ranks.weightedTailMidpoint_ones_eq_raw _ z.cut.pos hSc.1 hSc.2,hNear]
    ring
  have hInt : Integrable (fun p => (X' p+D' p+μ-μ)^2) U := by
    simpa only [add_sub_cancel_right,Pi.add_apply] using (hXLp.add hDLp).integrable_sq
  have hProj := projected_exception_risk_ae mG hμ (mY.comp hJ.measurable)
    (fun p => hInside (J p)) hG hInt
  rw [preserved_integral hJ ((mY.sub_const μ).pow_const 2)]
  simp only [add_sub_cancel_right] at hProj
  exact hProj.trans (by linarith only [hCorr,hBad])

end Search
end
end V8.RealModel
