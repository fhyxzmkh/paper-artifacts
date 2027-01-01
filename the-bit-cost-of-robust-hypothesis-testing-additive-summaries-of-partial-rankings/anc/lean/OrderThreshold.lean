import Threshold
import OrderBlocks
open Filter Finset Module
noncomputable section
open scoped Classical
namespace Certificate

theorem half_order_input {I E K V : Type} [Fintype I] [Fintype E] [Fintype V]
    (D : Instance I E K) {l r : E → V} (hs : Simple l r) :
    WeightedOrders D l r (Fintype.card V) (Real.sqrt (2/Real.pi)/2) := by
  intro x _
  obtain ⟨f,hf,he⟩ := weighted_half l r x hs
  refine ⟨f,hf,?_⟩
  rw [pair_eq]
  exact he

/-- No weighted-order assumption is needed for the smaller constant. -/
theorem lower_without_order_assumption {a : ℝ} (ha : a^4 < 1/(2*Real.pi)) :
    ∀ᶠ k : ℕ in atTop, ∀ {I E K : Type} [Fintype I] [Fintype E]
      {D : Instance I E K} {l r : E → Fin k} {d : ℕ} (hd : 3 ≤ d) (hk : d ≤ k),
      (k:ℝ) - d ≤ a * boundary k → GraphModel D l r → Simple l r →
      Ballots D l r (uniformDesign (Fin k) d hd (by simpa using hk)) →
      rankCost D.M D.y = (k-1).choose 2 ∧ rationalRank D.M D.y = (k-1).choose 2 := by
  have ha' : a^2 < Real.sqrt (2/Real.pi)/2 := by
    have hh : 2 / Real.pi = 4 * (1 / (2 * Real.pi)) := by field_simp; norm_num
    nlinarith [Real.sq_sqrt (by positivity : 0 ≤ 2/Real.pi),Real.sqrt_nonneg (2/Real.pi),sq_nonneg a]
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (below_gap ha')] with k h
  intro I E K _ _ D l r d hd hk hs G hsim C
  have he := (Fintype.card_fin k)
  have hh := half_order_input D hsim
  have hn : 0 ≤ (Fintype.card (Fin k):ℝ) - d := sub_nonneg.mpr (by rw [he]; exact_mod_cast hk)
  have hr := exact_of_gap (rotations C) hn hh (by
    rw [he];exact h _ (by rwa [he] at hn) hs)
  unfold ExactRank at hr
  rwa [G.cycles,cycle_dimension l r G.root G.star G.edges,Fintype.card_fin] at hr

#print axioms half_order_input
#print axioms lower_without_order_assumption
end Certificate