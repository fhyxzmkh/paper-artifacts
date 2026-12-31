import V8Math.BitOrder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Encoder

def HardPair (f : Encoder) (n : ℕ) (B : ℝ) : Prop :=
  ∃ x ∈ Icc (-1:ℝ) 1, ∃ y ∈ Icc (-1:ℝ) 1, ∃ p ∈ bitRange x (1/2) f.f,
    ∃ q ∈ bitRange y (1/2) f.f, B ≤ bitBayesBound n x y p q

variable {f : Encoder} {n : ℕ} {B δ : ℝ}

theorem HardPair.unflip (h : f.flip.HardPair n B) : f.HardPair n B := by
  obtain ⟨x,hx,y,hy,p,hp,q,hq,he⟩ := h
  refine ⟨x,hx,y,hy,1-p,(f.flip_range ..).mp hp,1-q,(f.flip_range ..).mp hq,?_⟩
  have hh : bitDistance (1-p) (1-q) = bitDistance p q := by
    simp only [bitDistance,sub_sub_cancel]
    ring
  rwa [bitBayesBound,hh]

theorem HardPair.unrev (h : f.rev.HardPair n B) : f.HardPair n B := by
  obtain ⟨x,hx,y,hy,p,hp,q,hq,he⟩ := h
  refine ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,
    -y,⟨by linarith [hy.2],by linarith [hy.1]⟩,
    p,(f.rev_range ..).mp hp,q,(f.rev_range ..).mp hq,?_⟩
  rw [bitBayesBound,show (-y - -x)/2 = -((y-x)/2) by ring,neg_sq]
  exact he

theorem HardPair.lower (h : f.HardPair n B) (d : ℕ → ℝ) :
    B ≤ sSup (coinLosses n (1/2) f d) := by
  obtain ⟨x,hx,y,hy,_,hp,_,hq,he⟩ := h
  exact he.trans (coin_pair_lower hx hy hp hq n d)

theorem HardPair.word (h : f.HardPair n B) (d : (Fin n → Bool) → ℝ) :
    ∃ x ∈ Icc (-1:ℝ) 1, ∃ y ∈ Icc (-1:ℝ) 1, ∃ P Q : Measure ℝ,
      InBand x (1/2) P ∧ InBand y (1/2) Q ∧
      B ≤ ((∫ z, (d (f.word n z)-x)^2 ∂privateLaw n P) +
       (∫ z, (d (f.word n z)-y)^2 ∂privateLaw n Q))/2 := by
  obtain ⟨x,hx,y,hy,_,⟨P,hp,rfl⟩,_,⟨Q,hq,rfl⟩,he⟩ := h
  let _ := hp.1
  let _ := hq.1
  exact ⟨x,hx,y,hy,P,Q,hp,hq,he.trans (private_word_bayes n f P Q x y d)⟩

theorem hard_of_overlap (h : ¬ f.Apart δ) (hd : 0 ≤ δ) (hb : B ≤ (δ/2)^2) (n : ℕ) :
    f.HardPair n B := by
  unfold Apart at h
  push Not at h
  obtain ⟨x,hx,y,hy,hs,p,hp,hq⟩ := h
  refine ⟨x,hx,y,hy,p,hp,p,hq,?_⟩
  have hh := pow_le_pow_left₀ (div_nonneg hd (by norm_num : (0:ℝ) ≤ 2))
    (div_le_div_of_nonneg_right hs (by norm_num : (0:ℝ) ≤ 2)) 2
  simpa [bitBayesBound,bitDistance] using hb.trans hh

theorem Rising.opposite (h : f.Rising δ) : f.rev.flip.Rising δ := by
  intro x hx y hy hxy
  have he := h (-y) ⟨by linarith [hy.2],by linarith [hy.1]⟩
    (-x) ⟨by linarith [hx.2],by linarith [hx.1]⟩ (by linarith)
  rw [(f.rev.flip_endpoints x).2,(f.rev.flip_endpoints y).1,
    (f.rev_endpoints x).1,(f.rev_endpoints y).2]
  linarith

theorem reduce_orientation (hd : δ ∈ Icc (0:ℝ) 2) (hb : B ≤ (δ/2)^2)
    (step : ∀ g : Encoder, g.Rising δ → g.HardPair n B) (f : Encoder) : f.HardPair n B := by
  by_cases h : f.Apart δ
  · rcases h.orientation hd.2 with hr|hr
    · exact step f hr
    · exact (step f.flip hr).unflip
  exact hard_of_overlap h hd.1 hb n

theorem private_lower (h : ∀ f : Encoder, f.HardPair n B) : B ≤ privateRisk n (1/2) := by
  refine le_csInf ⟨_,(thresholdRule 0, fun _ => 0),rfl⟩ ?_
  rintro _ ⟨⟨f,d⟩,rfl⟩
  exact (h f).lower d

end Encoder

end
end V8.RealModel
