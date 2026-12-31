import V8Math.MillSpare

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

def millPair (t x y : ℝ) := (x+y-2*t)/√2
def millSplit (t x y : ℝ) := millSpare t x+millSpare t y
def millNext (t x y v : ℝ) := gainMean (millPair t x y)+millSpare t v

theorem millPair_swap (t x y : ℝ) : millPair t x y = millPair t y x := by
  rw [millPair,millPair,add_comm x y]

theorem millAt_pair (t x y v : ℝ) :
    millAt t (x,y,v) =
    if millPair t x y ∈ millGate then millSplit t x y else millNext t x y v := by
  have he : groupU (translateTriple (-t) (x,y,v)) = millPair t x y := by
    unfold groupU translateTriple millPair
    dsimp only
    ring
  rw [millAt,GainRule.value,he]
  rfl

theorem millAt_exchange (t x y v : ℝ) : millAt t (x,y,v) = millAt t (y,x,v) := by
  rw [millAt_pair,millAt_pair,millNext,millNext,millPair_swap t x y,
    millSplit,millSplit,add_comm (millSpare t x)]

theorem millPair_raw (t x y : ℝ) : millPair t x y = rawPair (x,y)-√2*t := by
  have hr : √(2:ℝ)^2 = 2 := by norm_num
  simp only [millPair,rawPair]
  field_simp
  linarith only [congrArg (fun a : ℝ => a*t) hr]

theorem millPair_signal (t x y : ℝ) :
    √2*capBiasUnit*millPair t x y = capBiasUnit*(x+y-2*t) := by
  rw [millPair];field_simp

theorem millSplit_formula (t x y : ℝ) :
    millSplit t x y = √2*capBiasUnit*millPair t x y-
      (millRamp 0.038 (x-t)+millRamp 0.038 (y-t)) := by
  rw [millPair_signal]
  unfold millSplit millSpare millScore
  ring

theorem millPair_small {t x y : ℝ} (hg : millPair t x y ∈ millGate) :
    |√2*capBiasUnit*millPair t x y| ≤ 1.86 := by
  have hb := biasUnit_pos
  have hs : √(2:ℝ) ≤ 1.415 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  rw [abs_mul,abs_of_nonneg (by positivity : 0 ≤ √2*capBiasUnit)]
  have ho : |millPair t x y| ≤ 1.64 := hg.2.le
  exact (mul_le_mul (mul_le_mul hs biasUnit_upper hb.le (by norm_num)) ho
    (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem millSplit_bound {t x y : ℝ} (hg : millPair t x y ∈ millGate) :
    |millSplit t x y| ≤ 3.86 := by
  rw [millSplit_formula]
  apply (abs_sub _ _).trans
  apply (add_le_add (millPair_small hg) (abs_add_le _ _)).trans
  linarith only [millRamp_bound 0.038 (x-t),millRamp_bound 0.038 (y-t)]

theorem millNext_bound {t x y : ℝ} (hg : millPair t x y ∈ millGate) (v : ℝ) :
    |millNext t x y v| ≤ 3.86 + |millSpare t v| := by
  rw [millNext,gainMean]
  apply (abs_add_le _ _).trans
  apply add_le_add _ le_rfl
  apply (abs_sub _ _).trans
  rw [abs_mul 2,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  linarith only [millPair_small hg,oddGaussianTail_bound (millPair t x y)]

end
end V8.RealModel
