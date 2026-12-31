import V8Math.BitRare

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

abbrev BitString (n : ℕ) := Fin n → Bool

def wordRisk {n : ℕ} (d : BitString n → ℝ) (x p : ℝ) :=
  ∑ z, wordMass p z*(d z-x)^2

def invertBits (n : ℕ) : BitString n ≃ BitString n where
  toFun z i := !(z i)
  invFun z i := !(z i)
  left_inv z := by ext i;simp
  right_inv z := by ext i;simp

theorem wordRisk_invert {n : ℕ} (d : BitString n → ℝ) (x p : ℝ) :
    wordRisk (d ∘ invertBits n) x p = wordRisk d x (1-p) := by
  unfold wordRisk
  rw [← (invertBits n).sum_comp (fun z => wordMass (1-p) z*(d z-x)^2)]
  apply Finset.sum_congr rfl
  intro z _
  have he : wordMass (1-p) (invertBits n z) = wordMass p z := by
    apply Finset.prod_congr rfl
    intro i _
    change bitMass (1-p) (!(z i)) = bitMass p (z i)
    cases z i <;> simp [bitMass]
  rw [he]
  rfl

theorem wordRisk_neg {n : ℕ} (d : BitString n → ℝ) (x p : ℝ) :
    wordRisk (fun z => -d z) x p = wordRisk d (-x) p := by
  unfold wordRisk
  apply Finset.sum_congr rfl
  intro z _
  ring

namespace Encoder

def Blocks (f : Encoder) (n : ℕ) (B : ℝ) : Prop :=
  ∀ d : BitString n → ℝ, (∀ z, d z ∈ Icc (-1:ℝ) 1) →
    ∃ x ∈ Icc (-1:ℝ) 1, ∃ p ∈ bitRange x (1/2) f.f, B ≤ wordRisk d x p

variable {n : ℕ} {B C δ b : ℝ} {f : Encoder}

theorem HardPair.blocks (h : f.HardPair n B) : f.Blocks n B := by
  intro d _
  obtain ⟨x,hx,y,hy,p,hp,q,hq,he⟩ := h
  have hv {z r : ℝ} (hr : r ∈ bitRange z (1/2) f.f) : r ∈ Icc (0:ℝ) 1 := by
    rw [f.half_interval] at hr
    exact f.interval_valid z hr
  have hh : B ≤ (wordRisk d x p + wordRisk d y q)/2 := he.trans (word_bayes (hv hp) (hv hq) x y n d)
  rcases le_or_gt B (wordRisk d x p) with h|h
  · exact ⟨x,hx,p,hp,h⟩
  exact ⟨y,hy,q,hq,by linarith⟩

theorem Blocks.mono (h : f.Blocks n B) (hc : C ≤ B) : f.Blocks n C := by
  intro d hd
  obtain ⟨x,hx,p,hp,hh⟩ := h d hd
  exact ⟨x,hx,p,hp,hc.trans hh⟩

theorem Blocks.unflip (h : f.flip.Blocks n B) : f.Blocks n B := by
  intro d hd
  obtain ⟨x,hx,p,hp,hh⟩ := h (d ∘ invertBits n) (fun _ => hd _)
  rw [wordRisk_invert] at hh
  exact ⟨x,hx,1-p,(f.flip_range ..).mp hp,hh⟩

theorem Blocks.unrev (h : f.rev.Blocks n B) : f.Blocks n B := by
  intro d hd
  obtain ⟨x,hx,p,hp,hh⟩ := h (fun z => -d z) (fun z =>
    ⟨by linarith [(hd z).2],by linarith [(hd z).1]⟩)
  rw [wordRisk_neg] at hh
  exact ⟨-x,⟨by linarith [hx.2],by linarith [hx.1]⟩,p,(f.rev_range ..).mp hp,hh⟩

theorem Blocks.loss (h : f.Blocks n B) (d : ℕ → ℝ) : B ≤ sSup (coinLosses n (1/2) f d) := by
  obtain ⟨x,hx,_,⟨P,hp,rfl⟩,hh⟩ := h (fun z => clipLocation (d (onesCount z)))
    (fun _ => clipLocation_mem _)
  let _ := hp.1
  refine le_trans ?_ (le_csSup (coinLosses_bounded n (1/2) f d)
    (show (∫ z, (d (hits (coinScores f) 0 z)-x)^2 ∂privateLaw n P) ∈
      coinLosses n (1/2) f d from ⟨x,hx,P,hp,rfl⟩))
  rw [coin_count_loss]
  exact hh.trans (Finset.sum_le_sum (fun z _ => mul_le_mul_of_nonneg_left
    (clipLocation_sq hx _) (wordMass_nonneg (f.mean_range P) z)))

theorem blocks_lower (h : ∀ f : Encoder, f.Blocks n B) : B ≤ privateRisk n (1/2) := by
  refine le_csInf ⟨_,(thresholdRule 0, fun _ => 0),rfl⟩ ?_
  rintro _ ⟨⟨f,d⟩,rfl⟩
  exact (h f).loss d

end Encoder

end
end V8.RealModel
