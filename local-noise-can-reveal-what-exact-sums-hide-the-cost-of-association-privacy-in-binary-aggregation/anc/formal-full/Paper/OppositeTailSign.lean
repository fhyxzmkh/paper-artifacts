import Paper.SignMatchingProduct

set_option autoImplicit false

namespace Paper

open Filter
open scoped BigOperators

theorem exists_odd_sign_matching_product (f : ℝ → ℝ) (S : Finset ℝ)
    (hn : ∀ x ∉ S, f x ≠ 0) (hs : signConstantAwayFrom f S)
    (hL : ∀ᶠ x in atBot, 0 < f x) (hR : ∀ᶠ x in atTop, f x < 0) :
    ∃ J : Finset ℝ, J ⊆ S ∧ Odd J.card ∧ ∀ x ∉ S, 0 < f x*(∏ c ∈ J, (c-x)) := by
  obtain ⟨J,hJ,a,ha,h⟩ := exists_sign_matching_product f S hn hs
  have hLeft : ∀ᶠ x : ℝ in atBot, ∀ c ∈ S, x<c :=
    (Filter.eventually_all_finset S).mpr fun c _ => eventually_lt_atBot c
  have hRight : ∀ᶠ x : ℝ in atTop, ∀ c ∈ S, c<x :=
    (Filter.eventually_all_finset S).mpr fun c _ => eventually_gt_atTop c
  obtain ⟨x,hFx,hx⟩ := (hL.and hLeft).exists
  have hxS : x ∉ S := fun hxS => (lt_irrefl x) (hx x hxS)
  have ha1 : a = 1 := by
    rcases ha with ha|ha
    · have hprod : 0 < ∏ c ∈ J, (c-x) :=
        Finset.prod_pos fun c hc => sub_pos.mpr (hx c (hJ hc))
      have hxpos := h x hxS
      rw [ha,neg_one_mul] at hxpos
      exact ((mul_neg_of_pos_of_neg hFx (neg_neg_of_pos hprod)).not_gt hxpos).elim
    · exact ha
  simp only [ha1,one_mul] at h
  obtain ⟨y,hFy,hy⟩ := (hR.and hRight).exists
  have hyS : y ∉ S := fun hyS => (lt_irrefl y) (hy y hyS)
  have hyneg : (∏ c ∈ J, (c-y)) < 0 := by
    rcases mul_pos_iff.mp (h y hyS) with hpos|hneg
    · exact (hFy.not_gt hpos.1).elim
    · exact hneg.2
  have he : (∏ c ∈ J, (c-y)) = (-1 : ℝ)^J.card*(∏ c ∈ J, (y-c)) := by
    rw [← Finset.prod_const,← Finset.prod_mul_distrib]
    apply Finset.prod_congr rfl
    intro c _
    ring
  have hprod : 0 < ∏ c ∈ J, (y-c) := Finset.prod_pos fun c hc => sub_pos.mpr (hy c (hJ hc))
  have ho : Odd J.card := by
    rcases Nat.even_or_odd J.card with heven|hodd
    · rw [he,heven.neg_pow,one_pow,one_mul] at hyneg
      exact (hprod.not_gt hyneg).elim
    · exact hodd
  exact ⟨J,hJ,ho,h⟩

end Paper

