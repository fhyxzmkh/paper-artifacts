import OrderBoost
import Threshold
import Theorem

open Filter Finset Module
noncomputable section
open scoped Classical
namespace Certificate
variable {V E : Type} [Fintype V] [Fintype E]

omit [Fintype V] in
theorem skew_anti (l r : E → V) (x : E → ℝ) : Anti (skew l r x) := by
  intro i j
  unfold skew
  rw [← sum_neg_distrib]
  apply sum_congr rfl
  intro e _
  simp only [arc,and_comm (a := j = _),neg_sub]

theorem skew_pay (l r : E → V) (x : E → ℝ) (f : V → ℝ) :
    pay (skew l r x) f = 2 * scoreSum x l r f := by
  have he (i j) : cmp f j i = -cmp f i j := by
    unfold cmp
    split_ifs <;> linarith
  rw [pay,skew_pair,scoreSum,mul_sum]
  apply sum_congr rfl
  intro e _
  rw [he (l e) (r e)]
  ring

/-- Any fixed constant strictly below sqrt(2/pi) works uniformly for
all sufficiently large finite vertex sets and all real edge weights.
The threshold is independent of the graph and the edge weights. -/
theorem weighted_order_lower {b : ℝ} (hb : b < Real.sqrt (2/Real.pi)) :
    ∃ N : ℝ, ∀ {V E : Type} [Fintype V] [Fintype E], N ≤ num V →
    ∀ {l r : E → V}, Simple l r → ∀ x : E → ℝ,
    ∃ f : V → ℝ, Function.Injective f ∧
      b * mass x ≤ Real.sqrt (num V) * scoreSum x l r f := by
  let c := max b 0
  have hc : c < lam := max_lt hb lam_pos
  obtain ⟨N,hN⟩ := win_below hc
  refine ⟨N,?_⟩
  intro U J _ _ hn l r hs x
  obtain ⟨a,ha⟩ := hN hn (skew l r x) (skew_anti l r x)
  rw [skew_pay] at ha
  obtain ⟨f,hf,he⟩ := break_ties x l r a
  have h1 := mul_le_mul_of_nonneg_left (skew_mass l r x hs) (show 0 ≤ c from le_max_right _ _)
  change c * (2 * mass x) ≤ c * total (skew l r x) at h1
  have h2 := mul_le_mul_of_nonneg_right (show b ≤ c from le_max_left _ _) (mass_nn x)
  have h3 := mul_le_mul_of_nonneg_left he (Real.sqrt_nonneg (num U))
  exact ⟨f,hf,by linarith only [ha,h1,h2,h3]⟩

theorem weighted_orders_eventual {b : ℝ} (hb : b < Real.sqrt (2/Real.pi)) :
    ∀ᶠ k : ℕ in atTop, ∀ {I E K : Type} [Fintype I] [Fintype E]
      (D : Instance I E K) {l r : E → Fin k}, Simple l r → WeightedOrders D l r k b := by
  obtain ⟨N,hN⟩ := weighted_order_lower hb
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually (eventually_ge_atTop N)] with k hk
  intro I J K _ _ D l r hs x _
  have he : num (Fin k) = k := by simp [num]
  obtain ⟨f,hf,h⟩ := hN (V := Fin k) (by rwa [he]) hs x
  refine ⟨f,hf,?_⟩
  rw [he] at h
  rw [pair_eq]
  exact h

theorem simple_pairs (k : ℕ) :
    Simple (fun e : Pairs (Fin k) => e.val.1) (fun e => e.val.2) := by
  refine ⟨fun e => e.property.ne, fun e f h1 h2 => Subtype.ext (Prod.ext h1 h2),?_⟩
  intro e f h1 h2
  have h := e.property
  change e.val.1 = f.val.2 at h1
  change e.val.2 = f.val.1 at h2
  rw [h1,h2] at h
  exact f.property.not_ge h.le

/-- Original lower-side constant. Only the structural identification of
the table and the ballots remains. No order estimate is assumed. -/
theorem lower_rank_from_ballots {a : ℝ} (ha : a^4 < 2/Real.pi) :
    ∀ᶠ k : ℕ in atTop, ∀ {I E K : Type} [Fintype I] [Fintype E]
      {D : Instance I E K} {l r : E → Fin k} {d : ℕ} (hd : 3 ≤ d) (hk : d ≤ k),
      (k:ℝ) - d ≤ a * boundary k → GraphModel D l r → Simple l r →
      Ballots D l r (uniformDesign (Fin k) d hd (by simpa using hk)) →
      rankCost D.M D.y = (k-1).choose 2 ∧ rationalRank D.M D.y = (k-1).choose 2 := by
  obtain ⟨b,_,hb,hh⟩ := lower_rank_threshold ha
  filter_upwards [hh,weighted_orders_eventual hb] with k h hw
  intro I J K _ _ D l r d hd hk hs G hsim C
  exact h hd hk hs G C (hw D hsim)

#print axioms weighted_order_lower
#print axioms weighted_orders_eventual
#print axioms lower_rank_from_ballots

end Certificate