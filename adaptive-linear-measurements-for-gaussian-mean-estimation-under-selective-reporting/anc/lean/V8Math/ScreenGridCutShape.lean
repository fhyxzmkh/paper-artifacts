import V8Math.ScreenGridEnvelope

open Set
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

def cutProfile (cut : ℝ) (lower upper : ℝ → ℝ) (x : ℝ) :=
  if x < cut then upper x else lower x

theorem cutProfile_antitoneOn {s : Set ℝ} {lower upper : ℝ → ℝ}
    (hl : AntitoneOn lower s) (hu : AntitoneOn upper s) (hLU : ∀ x ∈ s, lower x ≤ upper x)
    (cut : ℝ) : AntitoneOn (cutProfile cut lower upper) s := by
  intro x hx y hy hxy
  by_cases hyc : y < cut
  · simpa only [cutProfile,ite_eq_left hyc,ite_eq_left (hxy.trans_lt hyc)] using hu hx hy hxy
  by_cases hxc : x < cut
  · simpa only [cutProfile,ite_eq_right hyc,ite_eq_left hxc] using (hl hx hy hxy).trans (hLU x hx)
  · simpa only [cutProfile,ite_eq_right hyc,ite_eq_right hxc] using hl hx hy hxy

theorem antitone_sign_cut {b : ℝ} (hb : 0 ≤ b) {g : ℝ → ℝ}
    (hg : AntitoneOn g (Icc 0 b)) :
    ∃ t ∈ Icc 0 b, ∀ x ∈ Icc 0 b, x ≠ t →
      (x < t → 0 ≤ g x) ∧ (t < x → g x < 0) := by
  let S : Set ℝ := {x | x ∈ Icc 0 b ∧ 0 ≤ g x} ∪ {0}
  have hS : BddAbove S := ⟨b,fun x hx => by
    rcases hx with hx|hx
    · exact hx.1.2
    · simpa only [mem_singleton_iff.mp hx] using hb⟩
  have hz : (0:ℝ) ∈ S := Or.inr rfl
  have hn : S.Nonempty := ⟨0,hz⟩
  refine ⟨sSup S,⟨le_csSup hS hz,csSup_le hn ?_⟩,?_⟩
  · intro x hx
    rcases hx with hx|hx
    · exact hx.1.2
    · simpa only [mem_singleton_iff.mp hx] using hb
  intro x hx _
  constructor
  · intro h
    obtain ⟨y,hy,hxy⟩ := exists_lt_of_lt_csSup hn h
    rcases hy with hy|hy
    · exact hy.2.trans (hg hx hy.1 hxy.le)
    · rw [mem_singleton_iff.mp hy] at hxy
      exact (hxy.not_ge hx.1).elim
  · intro h
    by_contra! hG
    exact h.not_ge (le_csSup hS (Or.inl ⟨hx,hG⟩))

theorem cutProfile_improves_weight {b : ℝ} (hb : 0 ≤ b) {weight f lower upper : ℝ → ℝ}
    (hw : AntitoneOn weight (Icc 0 b))
    (hl : ∀ x ∈ Icc 0 b, lower x ≤ f x) (hu : ∀ x ∈ Icc 0 b, f x ≤ upper x) :
    ∃ t ∈ Icc 0 b, ∀ x ∈ Icc 0 b, x ≠ t →
      0 ≤ weight x*(cutProfile t lower upper x-f x) := by
  obtain ⟨t,ht,hsign⟩ := antitone_sign_cut hb hw
  refine ⟨t,ht,?_⟩
  intro x hx hNe
  have hs := hsign x hx hNe
  rcases lt_or_gt_of_ne hNe with h|h
  · rw [cutProfile,ite_eq_left h]
    exact mul_nonneg (hs.1 h) (sub_nonneg.mpr (hu x hx))
  · rw [cutProfile,ite_eq_right h.not_gt]
    exact mul_nonneg_of_nonpos_of_nonpos (hs.2 h).le (sub_nonpos.mpr (hl x hx))

def pairRiskFormula (ρ m₁ m₂ r₁ r₂ : ℝ) :=
  ((m₁-m₂)^2+(1+ρ)*(r₁-m₁^2+r₂-m₂^2))/4

theorem pairRiskFormula_cut_linearization {ρ m b v w d s c : ℝ}
    (hρ : 0 ≤ ρ) (hj : d^2 ≤ s) :
    ((1+ρ)*c-(b+ρ*m)*d)/2 ≤
      pairRiskFormula ρ (m+d) b (v+2*c+s) w-pairRiskFormula ρ m b v w := by
  have errorNN : 0 ≤ s + ρ*(s-d^2) :=
    add_nonneg ((sq_nonneg d).trans hj) (mul_nonneg hρ (sub_nonneg.mpr hj))
  unfold pairRiskFormula
  nlinarith only [errorNN]

end ScreenGrid
end
end V8.RealModel