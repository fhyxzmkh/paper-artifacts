import Paper.LatticePackedArithmetic
import Paper.LatticeConvolutionPower

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {N : ℕ} [NeZero N]

def PackedLowerMass (Q B z : ℕ) (f : ZMod N → ℝ) : Prop :=
  ∃ a : ZMod N → ℕ, z = packCyclicDigits B a ∧ ∀ i, (a i : ℝ)/Q ≤ f i

theorem PackedLowerMass.unpacked_sum_le {Q : ℕ} {f : ZMod N → ℝ}
    (hQ : 0 < Q) (hf : ∑ i, f i = 1) {a : ZMod N → ℕ}
    (ha : ∀ i, (a i : ℝ)/Q ≤ f i) : ∑ i, a i ≤ Q := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun i _ => ha i
  rw [← Finset.sum_div, hf, div_le_one (by exact_mod_cast hQ : (0 : ℝ) < Q)] at h
  exact_mod_cast h

theorem PackedLowerMass.primitive {p l z w : ℕ} (hl : 0 < l) {f g : ZMod N → ℝ}
    (hMass : (2^p)^2 < 2^(p+l)-1) (hMask : N*(2^l-1) < 2^(p+l)-1)
    (hf : ∑ i, f i = 1) (hg : ∑ i, g i = 1)
    (hz : PackedLowerMass (2^p) (2^(p+l)) z f)
    (hw : PackedLowerMass (2^p) (2^(p+l)) w g) :
    PackedLowerMass (2^p) (2^(p+l)) (packedRoundedMultiply N p l z w) (cyclicConvolution f g) := by
  obtain ⟨a,rfl,ha⟩ := hz
  obtain ⟨b,rfl,hb⟩ := hw
  have hQ : 0 < (2 : ℕ)^p := pow_pos (by decide) _
  have hA := PackedLowerMass.unpacked_sum_le hQ hf ha
  have hB := PackedLowerMass.unpacked_sum_le hQ hg hb
  refine ⟨roundedCyclicConvolution (2^p) a b, ?_, roundedCyclicConvolution_le hQ ha hb⟩
  exact packedRoundedMultiply_eq hl a b ((Nat.mul_le_mul hA hB).trans_lt (by simpa only [pow_two] using hMass)) hMask

theorem PackedLowerMass.base {N : ℕ} [NeZero N] {p l : ℕ} :
    PackedLowerMass (2^p) (2^(p+l)) (2^p) (cyclicPointMass : ZMod N → ℝ) := by
  refine ⟨fun i => if i = 0 then 2^p else 0, ?_, fun i => ?_⟩
  · simp [packCyclicDigits, ite_mul]
  · by_cases hi : i = 0 <;> simp [hi, cyclicPointMass]


theorem PackedLowerMass.score {Q B z : ℕ} {f : ZMod N → ℝ}
    (hQ : 0 < Q) (hB : 1 < B) (hQB : Q < B-1) (hBudget : Q*(2*N) < B-1)
    (hf : ∑ i, f i = 1) (hz : PackedLowerMass Q B z f)
    (g : ZMod N → ℕ) (hg : ∀ i, g i ≤ 2) :
    let dot := ((z*packCyclicDigits B (fun i => g (-i))) % (B^N-1)) % B
    let observed := (dot : ℝ)/(2*Q)
    let target := ∑ i, f i*((g i : ℝ)/2)
    observed ≤ target ∧ target-observed ≤ 1-(↑(z%(B-1)) : ℝ)/Q := by
  obtain ⟨a,rfl,ha⟩ := hz
  have hA := PackedLowerMass.unpacked_sum_le hQ hf ha
  have hG : ∑ i : ZMod N, g (-i) ≤ 2*N := by
    have h := Finset.sum_le_sum (s := (Finset.univ : Finset (ZMod N))) (fun i _ => hg (-i))
    simpa only [Finset.sum_const, Finset.card_univ, ZMod.card, nsmul_eq_mul, Nat.cast_id, Nat.mul_comm N 2] using h
  have hdot := packedDigit_dot B hB a (fun i => g (-i)) ((Nat.mul_le_mul hA hG).trans_lt hBudget)
  simp only [neg_neg] at hdot
  have hmass := packCyclicDigits_mass_mod B hB a (hA.trans_lt hQB)
  have hScore (i : ZMod N) : (g i : ℝ)/2 ∈ Set.Icc (0 : ℝ) 1 := by
    exact ⟨by positivity, (div_le_one (by norm_num)).2 (by exact_mod_cast hg i)⟩
  have h := acceptance_rounding_error ha hf hScore
  dsimp only
  rw [hdot, hmass, Nat.cast_sum, Finset.sum_div, Nat.cast_sum, Finset.sum_div]
  simpa only [Nat.cast_mul, div_mul_div_comm, one_mul, mul_comm (2 : ℝ)] using h

end Paper

