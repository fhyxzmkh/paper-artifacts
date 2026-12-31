import V8Math.OrderEvent

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

open scoped Classical

theorem chance_step (s : Set ℕ) {x : ℝ} (hx : x ∈ Icc 0 1) (n : ℕ) :
    chance (n+1) s x = x*chance n (Nat.succ ⁻¹' s) x+(1-x)*chance n s x := by
  let G := fun p : ℝ × Reports n =>
    (if p.1 < x then 1 else 0) + below p.2 x
  let f := fun p => if G p ∈ s then (1:ℝ) else 0
  have mg : Measurable G :=
    (Measurable.ite (measurableSet_lt measurable_fst measurable_const) measurable_const
      measurable_const).add (below_meas measurable_snd measurable_const)
  have mf : Measurable f := Measurable.ite (mg (Set.to_countable s).measurableSet)
    measurable_const measurable_const
  have hi : Integrable f (uniformCoin.prod (uniformSample n)) := by
    apply Integrable.of_bound mf.aestronglyMeasurable 1
    exact ae_of_all _ fun p => by unfold f;split <;> simp
  have h1 : (∫ p, f p ∂uniformCoin.prod (uniformSample n)) = chance (n+1) s x := by
    rw [preserved_integral (split 0) mf,← one_mul (chance (n+1) s x),← chance_integral]
    apply integral_congr_ae
    apply ae_of_all
    intro y
    simp only [f,G,below,Fin.sum_univ_succAbove _ (0 : Fin (n+1))]
  have h2 (u : ℝ) : (∫ y, f (u,y) ∂uniformSample n) =
      if u < x then chance n (Nat.succ ⁻¹' s) x else chance n s x := by
    by_cases h : u < x
    · simp only [f,G,ite_eq_left h,Nat.one_add]
      simpa only [mem_preimage,one_mul] using chance_integral n (Nat.succ ⁻¹' s) x 1
    · simp only [f,G,ite_eq_right h,zero_add]
      simpa only [one_mul] using chance_integral n s x 1
  rw [← h1,integral_prod _ hi]
  simp_rw [h2]
  exact coin_step hx _ _

theorem chance_zero (s : Set ℕ) (x : ℝ) :
    chance 0 s x = if 0 ∈ s then 1 else 0 := by
  rw [← one_mul (chance 0 s x),← chance_integral]
  simp [below]

theorem chance_none (n : ℕ) (x : ℝ) : chance n ∅ x = 0 := by simp [chance,event]

end Ranks

end
end V8.RealModel
