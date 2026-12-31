import V8Math.WindowClip
import V8Math.PairMinimax

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem symmetric_square {f : Ω → ℝ} (mf : Measurable f) (bf : UniformBound f) (θ u : ℝ) :
    (∫ x, (f x-(θ+u))^2 ∂P) + (∫ x, (f x-(θ-u))^2 ∂P) =
    2*((∫ x, (f x-θ)^2 ∂P)+u^2) := by
  have hi (c : ℝ) : Integrable (fun x => (f x-c)^2) P :=
    (bf.sub (UniformBound.const c)).sq.integrable ((mf.sub_const c).pow_const _)
  rw [← integral_add (hi _) (hi _)]
  simp_rw [show ∀ x, (f x-(θ+u))^2+(f x-(θ-u))^2 = 2*((f x-θ)^2+u^2) by intro x;ring]
  rw [integral_const_mul,integral_add (hi θ) (integrable_const _),integral_const,
    probReal_univ,one_smul]

end

namespace QueryStrategy

variable {N m : ℕ} (q : QueryStrategy N m) {G A B : Measure ℝ} {θ u ε η L : ℝ}

def localRisk (L θ : ℝ) (G : Measure ℝ) :=
  ∫ x, (windowClip L (q.action x)-θ)^2 ∂q.recordLaw G

theorem local_bound (h : HardPair q.policy q.seed.law G A B θ u ε η)
    (he : 0 ≤ η) (hL : |θ|+|u| ≤ L) (hl : L ≤ 1) :
    q.localRisk L θ G + u^2 ≤ q.risk ε + 4*L^2*√η := by
  let _ := h.prob
  let _ := h.plus.1
  let _ := h.minus.1
  let _ := q.policy.iidLaw_prob q.seed.law G
  let _ := q.policy.iidLaw_prob q.seed.law A
  let _ := q.policy.iidLaw_prob q.seed.law B
  have hp := (abs_add_le θ u).trans hL
  have hm := (abs_sub θ u).trans hL
  have ha := window_transfer h.acPlus he h.klPlus hp q.action_meas (q.loss_int _ A)
  have hb := window_transfer h.acMinus he h.klMinus hm q.action_meas (q.loss_int _ B)
  have h1 := q.loss_le (abs_le.mp (hp.trans hl)) h.plus
  have h2 := q.loss_le (abs_le.mp (hm.trans hl)) h.minus
  have h0 := (abs_nonneg _).trans hp
  have hbounded : UniformBound (fun x => windowClip L (q.action x)) :=
    ⟨L,h0,fun _ => windowClip_abs h0 _⟩
  have heq := symmetric_square (P := q.policy.iidLaw q.seed.law G)
    (show Measurable (fun x => windowClip L (q.action x)) from
      (windowClip_meas _).comp q.action_meas) hbounded θ u
  unfold loss recordLaw at h1 h2
  unfold localRisk recordLaw
  linarith only [h1,h2,heq,ha,hb]

end QueryStrategy

end
end V8.RealModel
