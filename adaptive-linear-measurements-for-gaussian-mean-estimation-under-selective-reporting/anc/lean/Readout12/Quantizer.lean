import V8Math.Coins
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.Probability.Kernel.Composition.Prod

open MeasureTheory ProbabilityTheory Set
open scoped ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel.Readout12

noncomputable section

abbrev Code := Fin 4096

/-- A code is carried by precisely twelve Boolean storage positions. -/
def codeBits : Code ≃ BitVec 12 where
  toFun i := ⟨i⟩
  invFun b := b.toFin
  left_inv := fun _ => rfl
  right_inv := by intro b; cases b; rfl

theorem code_cardinality : Fintype.card Code = 2^12 := by
  norm_num [Code]

/-- Reuse the independent uniform [0,1) coins of the real model. -/
abbrev unitNoise : Measure ℝ := uniformCoin

def gridStep (r : ℝ) : ℝ := 2 * r / 4095

def decode (r : ℝ) (i : Code) : ℝ := -r + gridStep r * (i.val : ℝ)

def gridPosition (r x : ℝ) : ℝ := max 0 (min 4095 ((x + r) / gridStep r))

/-- The last point is reached from the final interval with right-point probability one. -/
def leftCode (r x : ℝ) : Code :=
  ⟨min 4094 ⌊gridPosition r x⌋₊, (min_le_left _ _).trans_lt (by decide)⟩

def rightCode (r x : ℝ) : Code :=
  ⟨(leftCode r x).val + 1, by
    have hb : (leftCode r x).val ≤ 4094 := min_le_left _ _
    omega⟩

def fraction (r x : ℝ) : ℝ := gridPosition r x - (leftCode r x).val

def encode (r x u : ℝ) : Code :=
  if coin u < fraction r x then rightCode r x else leftCode r x

def quantize (r x u : ℝ) : ℝ := decode r (encode r x u)

theorem gridStep_pos {r : ℝ} (hr : 0 < r) : 0 < gridStep r := by
  unfold gridStep
  positivity

theorem decode_measurable (r : ℝ) : Measurable (decode r) :=
  measurable_of_countable _

theorem gridPosition_measurable (r : ℝ) : Measurable (gridPosition r) := by
  unfold gridPosition
  fun_prop

theorem leftCode_measurable (r : ℝ) : Measurable (leftCode r) :=
  (measurable_of_countable (fun n : ℕ =>
    (⟨min 4094 n, (min_le_left _ _).trans_lt (by decide)⟩ : Code))).comp
    (gridPosition_measurable r).nat_floor

theorem rightCode_measurable (r : ℝ) : Measurable (rightCode r) :=
  (measurable_of_countable (fun n : ℕ =>
    (⟨min 4094 n + 1, by
      have hb := min_le_left 4094 n
      omega⟩ : Code))).comp (gridPosition_measurable r).nat_floor

theorem fraction_measurable (r : ℝ) : Measurable (fraction r) :=
  (gridPosition_measurable r).sub
    ((measurable_of_countable (fun i : Code => (i.val : ℝ))).comp (leftCode_measurable r))

theorem encode_measurable (r : ℝ) : Measurable (fun z : ℝ × ℝ => encode r z.1 z.2) :=
  Measurable.ite
    (measurableSet_lt (coin_meas.comp measurable_snd) ((fraction_measurable r).comp measurable_fst))
    ((rightCode_measurable r).comp measurable_fst)
    ((leftCode_measurable r).comp measurable_fst)

theorem encode_at_measurable (r x : ℝ) : Measurable (encode r x) := by
  unfold encode
  exact Measurable.ite (measurableSet_lt coin_meas measurable_const)
    measurable_const measurable_const

theorem quantize_measurable (r : ℝ) : Measurable (fun z : ℝ × ℝ => quantize r z.1 z.2) :=
  (decode_measurable r).comp (encode_measurable r)

theorem gridPosition_mem (r x : ℝ) : gridPosition r x ∈ Icc (0:ℝ) 4095 :=
  ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem fraction_mem (r x : ℝ) : fraction r x ∈ Icc (0:ℝ) 1 := by
  have hb := gridPosition_mem r x
  have hlo : ((leftCode r x).val : ℝ) ≤ gridPosition r x := by
    exact (show ((min 4094 ⌊gridPosition r x⌋₊ : ℕ) : ℝ) ≤ (⌊gridPosition r x⌋₊ : ℝ)
      by exact_mod_cast min_le_right (4094 : ℕ) ⌊gridPosition r x⌋₊).trans (Nat.floor_le hb.1)
  have hhi : gridPosition r x ≤ ((leftCode r x).val : ℝ) + 1 := by
    change gridPosition r x ≤ ((min 4094 ⌊gridPosition r x⌋₊ : ℕ) : ℝ) + 1
    by_cases h : ⌊gridPosition r x⌋₊ ≤ 4094
    · rw [min_eq_right h]
      exact (Nat.lt_floor_add_one _).le
    · rw [min_eq_left (le_of_lt (lt_of_not_ge h))]
      norm_num
      exact hb.2
  exact ⟨sub_nonneg.mpr hlo, (sub_le_iff_le_add).mpr (by simpa [add_comm] using hhi)⟩

theorem left_ne_right (r x : ℝ) : leftCode r x ≠ rightCode r x := by
  intro h
  have hval : (leftCode r x).val = (leftCode r x).val + 1 := congrArg Fin.val h
  omega

theorem decode_inRange {r : ℝ} (hr : 0 ≤ r) (i : Code) : decode r i ∈ Icc (-r) r := by
  have hstep : 0 ≤ gridStep r := by unfold gridStep; positivity
  have hi : (i.val : ℝ) ≤ 4095 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  unfold decode
  constructor
  · have := mul_nonneg hstep (Nat.cast_nonneg i.val)
    linarith
  · have := mul_le_mul_of_nonneg_left hi hstep
    unfold gridStep at this ⊢
    linarith

theorem gridPosition_eq_of_inRange {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    gridPosition r x = (x + r) / gridStep r := by
  have hstep := gridStep_pos hr
  have hlo : 0 ≤ (x + r) / gridStep r := div_nonneg (by linarith [hx.1]) hstep.le
  have hhi : (x + r) / gridStep r ≤ 4095 :=
    (div_le_iff₀ hstep).2 (by unfold gridStep; linarith [hx.2])
  simp [gridPosition, min_eq_right hhi, max_eq_right hlo]

theorem gridPosition_below {r x : ℝ} (hr : 0 < r) (hx : x ≤ -r) : gridPosition r x = 0 := by
  have h : (x + r) / gridStep r ≤ 0 :=
    div_nonpos_of_nonpos_of_nonneg (by linarith) (gridStep_pos hr).le
  exact max_eq_left ((min_le_right _ _).trans h)

theorem gridPosition_above {r x : ℝ} (hr : 0 < r) (hx : r ≤ x) : gridPosition r x = 4095 := by
  have h : 4095 ≤ (x + r) / gridStep r :=
    (le_div_iff₀ (gridStep_pos hr)).2 (by unfold gridStep; linarith)
  rw [gridPosition, min_eq_left h, max_eq_right (by norm_num : (0:ℝ) ≤ 4095)]

theorem quantize_below {r x : ℝ} (hr : 0 < r) (hx : x ≤ -r) (u : ℝ) :
    quantize r x u = -r := by
  have hleft : (leftCode r x).val = 0 := by
    change min 4094 ⌊gridPosition r x⌋₊ = 0
    rw [gridPosition_below hr hx]
    simp
  have hf : fraction r x = 0 := by simp [fraction, gridPosition_below hr hx, hleft]
  simp [quantize, encode, hf, not_lt.mpr (coin_mem u).1, decode, hleft]

theorem quantize_above {r x : ℝ} (hr : 0 < r) (hx : r ≤ x) (u : ℝ) :
    quantize r x u = r := by
  have hleft : (leftCode r x).val = 4094 := by
    change min 4094 ⌊gridPosition r x⌋₊ = 4094
    rw [gridPosition_above hr hx]
    norm_num
  have hf : fraction r x = 1 := by norm_num [fraction, gridPosition_above hr hx, hleft]
  simp [quantize, encode, hf, (coin_mem u).2, decode, rightCode, hleft, gridStep]
  ring

theorem adjacent_spacing (r x : ℝ) :
    decode r (rightCode r x) - decode r (leftCode r x) = gridStep r := by
  simp only [decode, rightCode, Nat.cast_add, Nat.cast_one]
  ring

theorem left_error {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    decode r (leftCode r x) - x = -(gridStep r * fraction r x) := by
  have hpos : gridStep r * gridPosition r x = x + r := by
    rw [gridPosition_eq_of_inRange hr hx, mul_div_cancel₀ _ (gridStep_pos hr).ne']
  unfold decode fraction
  rw [mul_sub, hpos]
  ring

theorem right_error {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    decode r (rightCode r x) - x = gridStep r * (1 - fraction r x) := by
  rw [mul_sub, mul_one]
  linarith [adjacent_spacing r x, left_error hr hx]

theorem quantize_error {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) (u : ℝ) :
    |quantize r x u - x| ≤ gridStep r := by
  have hf := fraction_mem r x
  have hs := (gridStep_pos hr).le
  unfold quantize encode
  split
  · rw [right_error hr hx, abs_of_nonneg (mul_nonneg hs (sub_nonneg.mpr hf.2))]
    exact mul_le_of_le_one_right hs (sub_le_self _ hf.1)
  · rw [left_error hr hx, abs_neg, abs_of_nonneg (mul_nonneg hs hf.1)]
    exact mul_le_of_le_one_right hs hf.2

theorem encode_right_prob (r x : ℝ) :
    unitNoise.real {u | encode r x u = rightCode r x} = fraction r x := by
  have he : {u | encode r x u = rightCode r x} = {u | coin u < fraction r x} := by
    ext u
    by_cases hu : coin u < fraction r x <;> simp [encode, hu, left_ne_right r x]
  rw [he]
  exact coin_success _ (fraction_mem r x)

theorem encode_left_prob (r x : ℝ) :
    unitNoise.real {u | encode r x u = leftCode r x} = 1 - fraction r x := by
  let s : Set ℝ := {u | coin u < fraction r x}
  have hs : MeasurableSet s := measurableSet_lt coin_meas measurable_const
  have he : {u | encode r x u = leftCode r x} = sᶜ := by
    ext u
    by_cases hu : coin u < fraction r x
    · simp [s, encode, hu, (left_ne_right r x).symm]
    · simp [s, encode, hu]
  rw [he, measureReal_compl hs, probReal_univ]
  exact congrArg (fun p : ℝ => 1-p) (coin_success _ (fraction_mem r x))

def encodeKernel (r : ℝ) : Kernel ℝ Code :=
  (Kernel.id ×ₖ Kernel.const ℝ unitNoise).map (fun z : ℝ × ℝ => encode r z.1 z.2)

theorem encodeKernel_apply (r x : ℝ) : encodeKernel r x = unitNoise.map (encode r x) := by
  ext s hs
  rw [encodeKernel, Kernel.map_apply' _ (encode_measurable r) _ hs,
    Kernel.id_prod_apply' _ _ (encode_measurable r hs),
    Kernel.const_apply, Measure.map_apply (encode_at_measurable r x) hs]
  rfl

instance encodeKernel_markov (r : ℝ) : IsMarkovKernel (encodeKernel r) :=
  ⟨fun x => by
    rw [encodeKernel_apply]
    exact (Measure.isProbabilityMeasure_map_iff (encode_at_measurable r x).aemeasurable).2 inferInstance⟩

private theorem encode_piecewise (r x : ℝ) (f : Code → ℝ) :
    (fun u => f (encode r x u)) =
      ({u | coin u < fraction r x} : Set ℝ).piecewise
        (fun _ => f (rightCode r x)) (fun _ => f (leftCode r x)) := by
  funext u
  by_cases hu : coin u < fraction r x <;> simp [encode, hu]

theorem integrable_encode (r x : ℝ) (f : Code → ℝ) :
    Integrable (fun u => f (encode r x u)) unitNoise := by
  rw [encode_piecewise]
  exact Integrable.piecewise (measurableSet_lt coin_meas measurable_const).nullMeasurableSet
    (integrable_const _).integrableOn (integrable_const _).integrableOn

theorem integral_encode (r x : ℝ) (f : Code → ℝ) :
    (∫ u, f (encode r x u) ∂unitNoise) =
      fraction r x * f (rightCode r x) + (1 - fraction r x) * f (leftCode r x) := by
  let s : Set ℝ := {u | coin u < fraction r x}
  have hs : MeasurableSet s := measurableSet_lt coin_meas measurable_const
  have hmass : unitNoise.real s = fraction r x := coin_success _ (fraction_mem r x)
  rw [encode_piecewise]
  change (∫ u, s.piecewise (fun _ => f (rightCode r x)) (fun _ => f (leftCode r x)) u
    ∂unitNoise) = _
  rw [integral_piecewise hs (integrable_const _).integrableOn (integrable_const _).integrableOn,
    setIntegral_const, setIntegral_const, smul_eq_mul, smul_eq_mul, measureReal_compl hs,
    probReal_univ, hmass]

theorem quantize_unbiased {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    (∫ u, (quantize r x u - x) ∂unitNoise) = 0 := by
  change (∫ u, (fun i => decode r i - x) (encode r x u) ∂unitNoise) = _
  rw [integral_encode r x (fun i => decode r i - x), right_error hr hx, left_error hr hx]
  ring

theorem quantize_secondMoment {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    (∫ u, (quantize r x u - x)^2 ∂unitNoise) =
      gridStep r ^ 2 * (fraction r x * (1 - fraction r x)) := by
  change (∫ u, (fun i => (decode r i - x)^2) (encode r x u) ∂unitNoise) = _
  rw [integral_encode r x (fun i => (decode r i - x)^2), right_error hr hx, left_error hr hx]
  ring

theorem quantize_variance_bound {r x : ℝ} (hr : 0 < r) (hx : x ∈ Icc (-r) r) :
    (∫ u, (quantize r x u - x)^2 ∂unitNoise) ≤ (r / 4095)^2 := by
  rw [quantize_secondMoment hr hx]
  have hf : fraction r x * (1 - fraction r x) ≤ 1/4 := by
    nlinarith [sq_nonneg (fraction r x - 1/2)]
  calc
    _ ≤ gridStep r ^ 2 * (1/4) := mul_le_mul_of_nonneg_left hf (sq_nonneg _)
    _ = _ := by unfold gridStep; ring

end

end V8.RealModel.Readout12
