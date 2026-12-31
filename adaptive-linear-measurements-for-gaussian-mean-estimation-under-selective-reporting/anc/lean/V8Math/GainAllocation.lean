import V8Math.GainAverages

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

inductive GainAllocation (ε : ℝ) : ℕ → ℕ → ℝ → ℝ → ℝ → Prop
  | adaptive (k j : ℕ) (hk : 0 < k) (hj : j ≤ k) :
      GainAllocation ε k j (k*ε^2) (gainInfo+j/(k:ℝ)*signVariance) (3-capBiasUnit+j/(k:ℝ))
  | fixed (j : ℕ) : GainAllocation ε 0 j (j*ε^2) signVariance 1

def gainLeading (k j : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  shapeBias h + (k*ε^2*gainDerivative gainF h+j*ε^2*gainDerivative rawSignScore h)

variable {k j : ℕ} {ε q I D : ℝ} {h : ℝ → ℝ}

theorem GainAllocation.weights (a : GainAllocation ε k j q I D) :
    k*ε^2 ≤ q ∧ j*ε^2 ≤ q ∧ k*ε^2*gainInfo+j*ε^2*signVariance = q*I := by
  cases a with
  | adaptive k j hk hj =>
    have hn : 0 < (k:ℝ) := by exact_mod_cast hk
    refine ⟨le_rfl,mul_le_mul_of_nonneg_right (by exact_mod_cast hj) (sq_nonneg _),?_⟩
    field_simp
  | fixed j =>
    simp only [Nat.cast_zero,zero_mul,zero_add,le_refl,and_true]
    positivity

theorem GainAllocation.pos (a : GainAllocation ε k j q I D) : 0 ≤ q :=
  le_trans (by positivity) a.weights.1

theorem GainAllocation.range (a : GainAllocation ε k j q I D) : 0 ≤ I ∧ I ≤ 1.13 := by
  have hp : 0 ≤ signVariance := by linarith [signVariance_lower]
  have hu : signVariance ≤ 0.364 := by unfold signVariance;linarith [biasUnit_bounds.1]
  cases a with
  | adaptive k j hk hj =>
    have hn : 0 < (k:ℝ) := by exact_mod_cast hk
    have he := mul_le_of_le_one_left hp (show (j:ℝ)/k ≤ 1 from
      (div_le_one hn).mpr (by exact_mod_cast hj))
    have hi := gainInfo_bounds
    constructor
    · exact add_nonneg (by linarith [hi.1]) (by positivity)
    · linarith [hi.2]
  | fixed j => exact ⟨hp,by linarith⟩

theorem GainAllocation.bias (a : GainAllocation ε k j q I D) (hh : BandShape h) :
    |gainLeading k j ε h| ≤ gainBiasBound q I D := by
  unfold gainLeading
  cases a with
  | adaptive k j hk hj =>
    have hn : 0 < (k:ℝ) := by exact_mod_cast hk
    have he : k*ε^2*gainDerivative gainF h+j*ε^2*gainDerivative rawSignScore h =
        k*ε^2*(gainDerivative gainF h+j/(k:ℝ)*gainDerivative rawSignScore h) := by field_simp
    rw [he]
    exact gain_bias hh (by positivity) (by positivity)
  | fixed j =>
    simp only [Nat.cast_zero,zero_mul,zero_add]
    exact raw_profile.bias hh (by positivity)

end
end V8.RealModel
