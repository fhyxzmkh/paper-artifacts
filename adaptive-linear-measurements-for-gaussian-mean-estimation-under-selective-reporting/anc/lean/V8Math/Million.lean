import V8Math.Minimax
import V8Math.Mills

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

/-- A four-interval certificate avoids conditioning on the sign of the decoder. -/
theorem million_envelope {μ : ℝ} (hμ : μ ∈ Icc (-1:ℝ) 1) :
    (radius (1/2)^2 + 2/(1000000*Q (3.25-μ))) / localSlope 3.25 μ ^ 2 ≤ 0.0485 := by
  have reduce (x a b : ℝ) (ha : 0 < a) (hb : 0 < b) (hq : a ≤ 1000000 * Q x)
      (hx : 3.25-μ ≤ x) (hs : b ≤ localSlope 3.25 μ)
      (v : (0.55^2 + 2/a) / b^2 ≤ 0.0485) :
      (radius (1/2)^2 + 2/(1000000*Q (3.25-μ))) / localSlope 3.25 μ ^ 2 ≤ 0.0485 := by
    apply le_trans _ v
    apply div_le_div₀ (by positivity) _ (by positivity) (pow_le_pow_left₀ hb.le hs _)
    have hr : radius (1/2) = Real.log 3 / 2 := by norm_num [radius]
    rw [hr]
    exact add_le_add log3_bound (div_le_div_of_nonneg_left (by norm_num) ha
      (hq.trans (mul_le_mul_of_nonneg_left (Q_anti.antitone hx) (by norm_num))))
  obtain ⟨h₁,h₂,h₃,h₄⟩ := Q_sites
  have hs : 3.25-(μ+1)/2 ≤ localSlope 3.25 μ := le_max_right _ _
  by_cases h : μ ≤ -0.94
  · exact reduce 4.25 10 3.22 (by norm_num) (by norm_num) h₁ (by linarith [hμ.1])
      (by linarith) (by norm_num)
  by_cases h' : μ ≤ -0.74
  · exact reduce 4.19 12 3.12 (by norm_num) (by norm_num) h₂ (by linarith)
      (by linarith) (by norm_num)
  by_cases h'' : μ ≤ -0.25
  · exact reduce 3.99 25 2.875 (by norm_num) (by norm_num) h₃ (by linarith)
      (by linarith) (by norm_num)
  have hl : 2.55 ≤ localSlope 3.25 μ := by
    unfold localSlope
    rw [show (3.25:ℝ)-1 = 2.25 by norm_num]
    exact H_site.trans (le_max_left _ _)
  exact reduce 3.5 200 2.55 (by norm_num) (by norm_num) h₄ (by linarith) hl (by norm_num)

/-- The bound holds even when every marginal has a different density multiplier. -/
theorem million_decoder :
    sSup (countLosses 1000000 (1/2) 3.25) ≤ 0.0485 := by
  apply csSup_le (countLosses_nonempty _ (by norm_num) _)
  rintro x ⟨μ,hμ,p,hp,rfl⟩
  let instances : ∀ i, IsProbabilityMeasure (p i) := fun i => (hp i).1
  have hi : iIndepFun (fun i (y : Fin 1000000 → ℝ) => y i) (Measure.pi p) :=
    iIndepFun_pi (μ:=p) (X:=fun _ => id) (fun _ => measurable_id.aemeasurable)
  have hm (i : Fin 1000000) :
      InBand μ (1/2) ((Measure.pi p).map (Function.eval i)) := by
    rw [Measure.pi_map_eval]
    simpa using hp i
  have h := count_local (by decide : 0 < 1000000) hμ ⟨by norm_num,le_rfl⟩
    (fun i => measurable_pi_apply i) hi hm 3.25
  rw [show ((1000000:ℕ):ℝ) = 1000000 by norm_num] at h
  exact h.trans (million_envelope hμ)

/-- The R(C_{3.25}) upper bound in Theorem (finite), with explicit slack. -/
theorem million_count :
    countRisk 1000000 (1/2) 3.25 ≤ 0.0485 ∧
    countRisk 1000000 (1/2) 3.25 < 0.049 := by
  have h := (countRisk_le (by decide : 0 < 1000000)
    (ε:=1/2) ⟨by norm_num,le_rfl⟩ 3.25).trans million_decoder
  exact ⟨h,h.trans_lt (by norm_num)⟩

end
end V8.RealModel
