import V8Math.TreeRiskScale
import V8Math.TreeShortageLaw

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P : Measure Ω} {Q : Measure X} {f : Ω → X} {g : X → ℝ}

theorem pullback_square (hf : MeasurePreserving f P Q) (hg : MemLp g 2 Q) :
    (∫ x, (g (f x))^2 ∂P) = ∫ x, (g x)^2 ∂Q := by
  have hi := integral_map (f:=fun x => (g x)^2) hf.aemeasurable (hf.map_eq.symm ▸ hg.aestronglyMeasurable.pow 2)
  rw [hf.map_eq] at hi
  exact hi.symm

theorem pullback_mean (hf : MeasurePreserving f P Q) (hg : MemLp g 2 Q) :
    (∫ x, g (f x) ∂P) = ∫ x, g x ∂Q := by
  have hi := integral_map (f:=g) hf.aemeasurable (hf.map_eq.symm ▸ hg.aestronglyMeasurable)
  rw [hf.map_eq] at hi
  exact hi.symm

theorem coupled_rawTail_eq {n : ℕ} {ε t μ : ℝ} {P : Measure ℝ}
    (z : Ranks.Zone n ε t) (hp : InBand μ ε P) {u : Reports n}
    (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1)
    (hb : u ∈ Ranks.uncappedEvent n (ranks t ε) (cutoff t ε n)) :
    Ranks.rawTailMidpoint (ranks t ε) (Ranks.coupledReports P μ u) =
      Ranks.coupledTailMidpoint (Ranks.centeredLaw P μ) (ranks t ε) (cutoff t ε n) u+μ := by
  have he : ε < 1 := by linarith [z.sel.2]
  change Ranks.rawTailMidpoint (ranks t ε) (fun i => Ranks.coupledDraw (Ranks.centeredLaw P μ) u i+μ) = _
  rw [Ranks.rawTailMidpoint_translate z.cut,
    Ranks.coupledTailMidpoint_eq ((Ranks.centeredLaw_band hp).full he) hu hb]

theorem pullback_zone_correction {A B E : Type} [MeasurableSpace A] [MeasurableSpace B]
    [MeasurableSpace E] {M : Measure A} {Q : Measure B} {U : Measure E}
    [IsProbabilityMeasure U] {n : ℕ} {ε t : ℝ} (z : Ranks.Zone n ε t)
    {f : E → A} {g : E → B} (hf : MeasurePreserving f U M) (hg : MeasurePreserving g U Q)
    {X : A → ℝ} {D : B → ℝ} (hX : MemLp X 2 M) (hD : MemLp D 2 Q) {β ρ : ℝ}
    (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hb : |∫ a, X a ∂M| ≤ radius ε/t)
    (hv : variance X M ≤ 49/((ranks t ε:ℝ)*t^2))
    (hd : |∫ b, D b ∂Q| ≤ β/((ranks t ε:ℝ)*t))
    (hs : √(∫ b, D b^2 ∂Q) ≤ ρ/(√(ranks t ε:ℝ)*t)) :
    (∫ e, (X (f e)+D (g e))^2 ∂U) ≤ (∫ a, X a^2 ∂M) +
      (4*β+28*ρ+2*ρ^2)*(radius ε^2/t^4) := by
  have hx := hX.comp_measurePreserving hf
  have hdd := hD.comp_measurePreserving hg
  have hb' : |∫ e, X (f e) ∂U| ≤ radius ε/t := by
    rw [pullback_mean hf hX]
    exact hb
  have hv' : variance (fun e => X (f e)) U ≤ 49/((ranks t ε:ℝ)*t^2) := by
    rw [hf.variance_fun_comp hX.aemeasurable]
    exact hv
  have hd' : |∫ e, D (g e) ∂U| ≤ β/((ranks t ε:ℝ)*t) := by
    rw [pullback_mean hg hD]
    exact hd
  have hs' : √(∫ e, (D (g e))^2 ∂U) ≤ ρ/(√(ranks t ε:ℝ)*t) := by
    rw [pullback_square hg hD]
    exact hs
  have h := zone_correction_risk z hx hdd (by norm_num : 0 ≤ (49:ℝ)) hβ hρ hb' hv' hd' hs'
  simp only [Function.comp_apply] at h
  rw [pullback_square hf hX,show √(49:ℝ)=7 by rw [show (49:ℝ)=(7:ℝ)^2 by norm_num,sqrt_sq (by norm_num)],show 4*(7:ℝ)*ρ=28*ρ by ring] at h
  exact h

end Search
end
end V8.RealModel
