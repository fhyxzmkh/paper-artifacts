import V8Math.WordTransfer

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

def Near (f : Encoder) (x p e : ℝ) := f.lower x-e ≤ p ∧ p ≤ f.upper x+e

variable {f : Encoder} {e p q x y h a b : ℝ} {n : ℕ} {d : BitString n → ℝ}

theorem Near.project (hp : f.Near x p e) (he : 0 ≤ e) :
    ∃ r ∈ bitRange x (1/2) f.f, |p-r| ≤ e := by
  refine ⟨max (f.lower x) (min p (f.upper x)),?_,?_⟩
  · rw [f.half_interval]
    exact ⟨le_max_left _ _,max_le (f.ordered x) (min_le_right _ _)⟩
  rw [abs_le]
  unfold Near at hp
  simp only [max_def,min_def]
  split_ifs <;> constructor <;> linarith [hp.1,hp.2,f.ordered x]

def AllBelow (f : Encoder) (d : BitString n → ℝ) (B : ℝ) :=
  ∀ x ∈ Icc (-1:ℝ) 1, ∀ p ∈ bitRange x (1/2) f.f, wordRisk d x p < B

theorem AllBelow.near {B : ℝ} (hb : f.AllBelow d B)
    (hd : ∀ z, d z ∈ Icc (-1:ℝ) 1) (he : 0 ≤ e) (hx : x ∈ Icc (-1:ℝ) 1)
    (hp : p ∈ Icc (0:ℝ) 1) (ha : f.Near x p e) :
    wordRisk d x p < B + 4*n*e := by
  obtain ⟨r,hr,hh⟩ := ha.project he
  have hu := hb x hx r hr
  rw [f.half_interval] at hr
  exact lt_of_le_of_lt (word_transfer hp (f.interval_valid _ hr) hx hd)
    (add_lt_add_of_lt_of_le hu (mul_le_mul_of_nonneg_left hh (by positivity)))

def Hidden (f : Encoder) (x p h e : ℝ) := p ∈ Icc (0:ℝ) 1 ∧
  (x-h ∈ Icc (-1:ℝ) 1 ∧ f.Near (x-h) p e) ∧
  (x+h ∈ Icc (-1:ℝ) 1 ∧ f.Near (x+h) p e)

theorem AllBelow.hidden {B : ℝ} (hb : f.AllBelow d B)
    (hd : ∀ z, d z ∈ Icc (-1:ℝ) 1) (he : 0 ≤ e) (hh : f.Hidden x p h e) :
    wordRisk d x p + h^2 < B + 4*n*e := by
  have h₁ := hb.near hd he hh.2.1.1 hh.1 hh.2.1.2
  have h₂ := hb.near hd he hh.2.2.1 hh.1 hh.2.2.2
  rw [← word_sign]
  linarith only [h₁,h₂]

/-- Two possible centers, and at each center a second independent
    symmetric shift. Only the two centers are compared by affinity. -/
theorem four_locations (he : 0 ≤ e) (hp : f.Hidden x p h e) (hq : f.Hidden y q h e)
    (n : ℕ) : f.Blocks n (h^2+((y-x)/2)^2*(1-n*bitDistance p q)-4*n*e) := by
  intro d hd
  by_contra! hh
  have hb : f.AllBelow d (h^2+((y-x)/2)^2*(1-n*bitDistance p q)-4*n*e) := hh
  have hr := hb.hidden hd he hp
  have hs := hb.hidden hd he hq
  have ht : bitBayesBound n x y p q ≤ (wordRisk d x p+wordRisk d y q)/2 :=
    word_bayes hp.1 hq.1 x y n d
  unfold bitBayesBound at ht
  have hl := mul_le_mul_of_nonneg_left (affinity_linear hp.1 hq.1 n) (sq_nonneg ((y-x)/2))
  linarith only [hr,hs,ht,hl]

theorem reduce_rare {B : ℝ} (hd : a ∈ Ioc (0:ℝ) 0.41) (hb : b ∈ Ioc (0:ℝ) (1/2))
    (hm : B ≤ rareLoss n a b) (hs : ∀ g : Encoder, g.Rising a →
      (∀ z ∈ Icc (-1:ℝ) 1, g.meanBit z < b) → g.Blocks n B) : B ≤ privateRisk n (1/2) := by
  have hz : B ≤ (a/2)^2 := by
    refine hm.trans (mul_le_of_le_one_right (sq_nonneg _) (sub_le_self _ ?_))
    have h := hb.1
    positivity
  have hu (g : Encoder) (h : g.Rising a) : g.Blocks n B := by
    by_cases he : ∀ z ∈ Icc (-1:ℝ) 1, g.meanBit z ∉ Icc b (1-b)
    · rcases extreme_means hb.2 he with h₁|h₁
      · exact hs g h h₁
      · exact (hs _ h.opposite h₁).unflip.unrev
    push Not at he
    obtain ⟨z,hz,hq⟩ := he
    exact (moderate h hd hb.1 hz hq n).blocks.mono hm
  apply blocks_lower
  intro g
  by_cases h : g.Apart a
  · rcases h.orientation (by linarith [hd.2]) with hr|hr
    · exact hu _ hr
    · exact (hu _ hr).unflip
  exact (hard_of_overlap h hd.1.le hz n).blocks

end Encoder

end
end V8.RealModel
