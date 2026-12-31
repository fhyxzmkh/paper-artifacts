import V8Math.OrderFixedUpper
import V8Math.StarOffset
import V8Math.TargetBudget

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section

variable {ι : Type*} {F : Filter ι} {ε u : ι → ℝ} {m N : ι → ℕ} {b : ℝ}

theorem star_rounded_fixed_risk_bracket (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2))
    (hu : Tendsto u F atTop) (hb : 0 < b)
    (hm : ∀ᶠ i in F, |(m i:ℝ)-b*starBudget (ε i) (u i)| ≤ 1)
    (hN : ∀ᶠ i in F, m i ≤ N i) {ξ : ℝ} (hξ : 0 < ξ) :
    ∀ᶠ i in F,
      let t := fixedThreshold (m i) (ε i)
      sharpLoss (ε i) t (-ξ) ≤ fixedMinimax (N i) (m i) (ε i) ∧
      subsetMinimax (N i) (m i) 1 (ε i) ≤ sharpLoss (ε i) t ξ := by
  have hS := star_growth he hu
  have hpos := budget_positive hS hb (budget_rounded hS hm)
  have ht := (star_rounded he hu hb hm).2.2
  obtain ⟨T,hT⟩ := Ranks.tail_read_upper_uniform hξ
  let U := max (128:ℝ) (max T (128/ξ))
  filter_upwards [he,hpos,hN,ht.eventually (eventually_ge_atTop U)] with i hei hmi hNi hti
  let t := fixedThreshold (m i) (ε i)
  have hh : 128 ≤ t := (le_max_left _ _).trans hti
  have hT' : T ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans hti
  have hs := fixedThreshold_spec hei hmi
  let z : Ranks.Zone (m i) (ε i) t := ⟨hei,hs,hh⟩
  have hxi : 128/ξ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans hti
  have ht2 : t ≤ t^2 := by
    nlinarith only [mul_nonneg z.tp.le (show 0 ≤ t-1 by linarith only [hh])]
  have hrel : 128/t^6 ≤ ξ/t^4 := by
    have hhrel := (div_le_iff₀ hξ).mp (hxi.trans ht2)
    calc
      _ = (128/t^2)/t^4 := by field_simp
      _ ≤ _ := div_le_div_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos z.tp)).mpr (by simpa only [mul_comm] using hhrel))
        (pow_nonneg z.tp.le _)
  change sharpLoss (ε i) t (-ξ) ≤ fixedMinimax (N i) (m i) (ε i) ∧
    subsetMinimax (N i) (m i) 1 (ε i) ≤ sharpLoss (ε i) t ξ
  constructor
  · apply le_trans _ (fixed_sharp_lower hei hh hs (N i))
    unfold sharpLoss
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
    rw [show 1/t^2+(-2+ -ξ)/t^4 = 1/t^2-2/t^4-ξ/t^4 by ring]
    linarith only [hrel]
  · have heq : sharpLoss (ε i) t ξ = (radius (ε i))^2*(1/t^2-2/t^4+ξ/t^4) := by
      unfold sharpLoss
      ring
    rw [heq]
    apply read_subset_le hei.1.le (by norm_num) hNi (Ranks.rawTailMidpoint_meas _ _)
    intro μ hμ P hp
    exact hT z hT' hμ hp

theorem star_rounded_fixed_risk_limit (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2))
    (hu : Tendsto u F atTop) (hb : 0 < b)
    (hm : ∀ᶠ i in F, |(m i:ℝ)-b*starBudget (ε i) (u i)| ≤ 1)
    (hN : ∀ᶠ i in F, m i ≤ N i) :
    Tendsto (fun i => targetExcess (ε i) (u i) (fixedMinimax (N i) (m i) (ε i)))
      F (𝓝 (-2*log b)) := by
  refine tendsto_order.2 ⟨?_,?_⟩
  · intro a ha
    let ξ := (-2*log b-a)/2
    have hξ : 0 < ξ := div_pos (sub_pos.mpr ha) (by norm_num)
    have hl := star_rounded_loss he hu hb hm (ξ:= -ξ) (v:=fun _ => -ξ) tendsto_const_nhds
    filter_upwards [hl.eventually (lt_mem_nhds (show a < -2*log b + -ξ by dsimp [ξ]; linarith)),
      star_rounded_fixed_risk_bracket he hu hb hm hN hξ] with i hi hR
    exact hi.trans_le (mul_le_mul_of_nonneg_left (sub_le_sub_right hR.1 _) (by positivity))
  · intro a ha
    let ξ := (a-(-2*log b))/2
    have hξ : 0 < ξ := div_pos (sub_pos.mpr ha) (by norm_num)
    have hl := star_rounded_loss he hu hb hm (ξ:=ξ) (v:=fun _ => ξ) tendsto_const_nhds
    filter_upwards [hl.eventually (gt_mem_nhds (show -2*log b+ξ < a by dsimp [ξ]; linarith)),
      star_rounded_fixed_risk_bracket he hu hb hm hN hξ] with i hi hR
    have hh := (batch_le_subset (N i) (m i) 1 (ε i)).trans hR.2
    rw [batch_fixed] at hh
    exact (mul_le_mul_of_nonneg_left (sub_le_sub_right hh _) (by positivity)).trans_lt hi

end
end V8.RealModel

