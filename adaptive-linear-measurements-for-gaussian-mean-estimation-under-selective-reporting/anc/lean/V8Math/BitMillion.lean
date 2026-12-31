import V8Math.HardBitPair
import V8Math.BitSites

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

def guaranteed : ℝ := 0.028705

theorem million_factor {n : ℕ} (hn : (n:ℝ) = 1000000) {D : ℝ} (h : 1000000*D ≤ 0.38) :
    Real.exp (-0.381) ≤ (1-D/2)^(2*n) := by
  have he : Real.exp (-0.0000001905) ≤ 1-D/2 := by
    rw [Real.exp_neg]
    have hp : 0 < 1-D/2 := by linarith
    rw [inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have ha := mul_le_mul_of_nonneg_left (Real.add_one_le_exp 0.0000001905) hp.le
    linarith
  have hp := pow_le_pow_left₀ (Real.exp_pos _).le he (2*n)
  rw [← Real.exp_natCast_mul] at hp
  push_cast at hp
  rw [hn,show (2:ℝ)*1000000*(-0.0000001905) = -0.381 by norm_num] at hp
  exact hp

set_option maxRecDepth 5000 in
theorem bayes_numeric : 0.0287 < guaranteed ∧ guaranteed ≤ 0.205^2*Real.exp (-0.381) ∧
    guaranteed ≤ (0.339/2)^2 := by
  have hh := expOK_sound (-0.381) 0.6831 0.684 (by decide +kernel)
  push_cast at hh
  unfold guaranteed
  exact ⟨by norm_num,by linarith [hh.1],by norm_num⟩

theorem bayes_million {n : ℕ} (hn : (n:ℝ) = 1000000) {p q : ℝ}
    (h : 1000000 * bitDistance p q ≤ 0.38) :
    guaranteed ≤ bitBayesBound n (-1) (-0.59) p q := by
  rw [bitBayesBound,show ((-0.59:ℝ) - -1)/2 = 0.205 by norm_num]
  exact bayes_numeric.2.1.trans (mul_le_mul_of_nonneg_left (million_factor hn h) (sq_nonneg _))

def Candidate (f : Encoder) : Prop :=
  f.upper (-1) < f.lower (-0.59) ∧ f.lower (-0.59) ≤ 1/2 ∧ f.upper 0.661 < f.lower 1

theorem orient {n : ℕ} (hn : (n:ℝ) = 1000000)
    (step : ∀ g, Candidate g →
      1000000*bitDistance (g.upper (-1)) (g.lower (-0.59)) ≤ 0.38) :
    ∀ f : Encoder, f.HardPair n guaranteed := by
  have reduce (g : Encoder) (hg : g.Rising 0.339) (hs : g.lower (-0.59) ≤ 1/2) :
      g.HardPair n guaranteed := by
    have hc : Candidate g := ⟨hg _ (by constructor <;> norm_num) _
        (by constructor <;> norm_num) (by norm_num),hs,
      hg _ (by constructor <;> norm_num) _ (by constructor <;> norm_num) (by norm_num)⟩
    exact ⟨-1,by constructor <;> norm_num,-0.59,by constructor <;> norm_num,
      _,g.upper_mem _,_,g.lower_mem _,bayes_million hn (step _ hc)⟩
  apply Encoder.reduce_orientation (show (0.339:ℝ) ∈ Icc (0:ℝ) 2 by constructor <;> norm_num)
    bayes_numeric.2.2
  intro f h
  rcases le_or_gt (f.lower (-0.59)) (1/2) with hs|hs
  · exact reduce _ h hs
  have h₁ := h (-0.59) (by constructor <;> norm_num) 0.59
    (by constructor <;> norm_num) (by norm_num)
  have h₂ : f.rev.flip.lower (-0.59) ≤ 1/2 := by
    rw [(f.rev.flip_endpoints _).1,(f.rev_endpoints _).2,neg_neg]
    linarith [f.ordered (-0.59),f.ordered 0.59]
  exact (reduce _ h.opposite h₂).unflip.unrev

end PrivateBit

end
end V8.RealModel
