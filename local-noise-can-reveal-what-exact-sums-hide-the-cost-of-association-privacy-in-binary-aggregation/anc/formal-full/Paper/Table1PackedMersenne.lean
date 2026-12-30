import Paper.Table1PackedInput
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

set_option autoImplicit false

namespace Paper

def packedMersenneReduce (width slots x : ℕ) : ℕ :=
  let B := (2^width)^slots
  let M := B-1
  ((x &&& M)+(x/B)) % M

theorem packedMersenneReduce_eq (width slots x : ℕ) :
    packedMersenneReduce width slots x = x % ((2^width)^slots-1) := by
  simp only [packedMersenneReduce, ← pow_mul, Nat.and_two_pow_sub_one_eq_mod]
  let B := (2 : ℕ)^(width*slots)
  let M := B-1
  change (x%B+x/B)%M = x%M
  have hp : 0 < B := by dsimp [B]; positivity
  have hb : B = M+1 := by dsimp [M]; omega
  have he : x%B+B*(x/B) = (x%B+x/B)+M*(x/B) := by
    rw [show B*(x/B) = (M+1)*(x/B) from congrArg (fun k => k*(x/B)) hb]
    ring
  calc
    _ = ((x%B+x/B)+M*(x/B))%M := (Nat.add_mul_mod_self_left _ _ _).symm
    _ = (x%B+B*(x/B))%M := by rw [he]
    _ = _ := congrArg (fun k => k%M) (Nat.mod_add_div x B)

def packedMersenneMultiply (N p l a b : ℕ) : ℕ :=
  (packedMersenneReduce (p+l) N (a*b)/2^p) &&& packedDigitMask N l (p+l)

theorem packedMersenneMultiply_eq (N p l a b : ℕ) :
    packedMersenneMultiply N p l a b = packedRoundedMultiply N p l a b := by
  simp only [packedMersenneMultiply, packedMersenneReduce_eq, packedRoundedMultiply]

def packedMersennePowerLoop (N p l : ℕ) (pair current count : ℕ) : ℕ :=
  if _h : count = 0 then current else
    packedMersennePowerLoop N p l (packedMersenneMultiply N p l pair pair)
      (if count % 2 = 0 then current else packedMersenneMultiply N p l current pair) (count/2)
termination_by count
decreasing_by omega

theorem packedMersennePowerLoop_eq (N p l pair current count : ℕ) :
    packedMersennePowerLoop N p l pair current count = packedPowerLoop N p l pair current count := by
  induction count using Nat.strong_induction_on generalizing pair current with
  | ind count ih =>
    rw [packedMersennePowerLoop, packedPowerLoop]
    by_cases h : count = 0
    · rw [dite_eq_left h, dite_eq_left h]
    · rw [dite_eq_right h, dite_eq_right h]
      simp only [packedMersenneMultiply_eq]
      apply ih
      omega

def packedTable1PowerMersenne (P Q p l n row reversed : ℕ) : ℕ :=
  let pair := packedMersenneMultiply (P*Q) p l row reversed
  packedMersennePowerLoop (P*Q) p l pair (2^p) (n/2)

theorem packedTable1PowerMersenne_eq (P Q p l n row reversed : ℕ) :
    packedTable1PowerMersenne P Q p l n row reversed = packedTable1Power P Q p l n row reversed := by
  simp only [packedTable1PowerMersenne, packedTable1Power, packedMersenneMultiply_eq, packedMersennePowerLoop_eq]

end Paper

