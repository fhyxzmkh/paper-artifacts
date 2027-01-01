import FirstSaving
open Filter Topology Module
open scoped Classical
noncomputable section
namespace Certificate
variable {I E K V S A : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype S] [Fintype A]


theorem tails_small {a c : ℝ} (ha : 0 < a) (hc : 0 < c) :
    ∀ᶠ k : ℝ in atTop, ∀ s : ℝ, s ≤ k → a * boundary k ≤ s →
      Real.exp k * (2 * Real.exp (-c * (s*(s-1)/2))) < 1 / 2 := by
  have he := above_gap (a := a) (b := c*a^2/4) (u := c) ha hc
    (by nlinarith [show 0 < c*a^2 by positivity])
  filter_upwards [he,eventually_gt_atTop (Real.log 4),
    Real.tendsto_sqrt_atTop.eventually (eventually_gt_atTop (2 / (c*a^2/4))),
    eventually_gt_atTop (0:ℝ)] with k hk hk' hq hk0
  intro s hs hsk
  have h1 := mul_lt_mul_of_pos_left ((div_lt_iff₀ (by positivity : 0 < c*a^2/4)).mp hq) hk0
  have h2 : k + -c * (s*(s-1)/2) < -Real.log 4 := by nlinarith only [h1,hk',hk s hs hsk]
  have h3 := Real.exp_lt_exp.mpr h2
  rw [Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num)] at h3
  linarith


structure SignEstimates (D : Instance I E K) (o : I → S) (draw : A → E → ℚ)
    (k s b u c : ℝ) : Prop where
  count : (Fintype.card S:ℝ) ≤ Real.exp k
  target : ((Finset.univ.filter fun ω => ¬ targetOK D (draw ω) (b*(k*Real.sqrt k))).card:ℝ)
    ≤ (Fintype.card A:ℝ)/2
  capacity : ∀ j,
    ((Finset.univ.filter fun ω => ¬ capacityOK D o (draw ω) j (u*(s*(s-1)/2))).card:ℝ)
      ≤ 2 * Real.exp (-c * (s*(s-1)/2)) * Fintype.card A

theorem sign_union [Nonempty A] {D : Instance I E K} {o : I → S} {draw : A → E → ℚ}
    {k s b u c : ℝ} (h : SignEstimates D o draw k s b u c)
    (ht : Real.exp k * (2 * Real.exp (-c * (s*(s-1)/2))) < 1 / 2) :
    smallBadSets D o draw (b*(k*Real.sqrt k)) (u*(s*(s-1)/2)) := by
  have h1 := Finset.sum_le_sum (s := Finset.univ) (fun j _ => h.capacity j)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,← mul_assoc] at h1
  have h2 := (mul_le_mul_of_nonneg_right h.count (by positivity :
    0 ≤ 2 * Real.exp (-c * (s*(s-1)/2)))).trans_lt ht
  have h3 := h1.trans_lt (mul_lt_mul_of_pos_right h2 (by positivity : (0:ℝ) < Fintype.card A))
  unfold smallBadSets
  apply Nat.cast_lt (α := ℝ) |>.mp
  rw [Nat.cast_add,Nat.cast_sum]
  linarith only [h3,h.target]

theorem first_saving_of_tails {a : ℝ} (ha : 0 < a) (ha' : a^4 > 2*Real.pi) :
    ∃ b u : ℝ, Real.sqrt (Real.pi/2) < b ∧ 0 < u ∧ u < 1 ∧
    ∀ c : ℝ, 0 < c → ∀ᶠ k : ℝ in atTop, ∀ {I E K S A : Type} [Fintype I] [Nonempty I]
      [Fintype E] [Fintype S] [Fintype A] [Nonempty A]
      {D : Instance I E K} {o : I → S} {draw : A → E → ℚ} {s : ℝ},
      s ≤ k → a * boundary k ≤ s → SignEstimates D o draw k s b u c → Saved D := by
  obtain ⟨b,u,hb,hu,hu',hg⟩ := first_saving_upper ha ha'
  refine ⟨b,u,hb,hu,hu',fun c hc => ?_⟩
  filter_upwards [hg,tails_small ha hc] with k h h'
  intro I E K S A _ _ _ _ _ _ D o draw s hs hsk hp
  exact h hs hsk (sign_union hp (h' s hs hsk))

#print axioms first_saving_of_tails

end Certificate