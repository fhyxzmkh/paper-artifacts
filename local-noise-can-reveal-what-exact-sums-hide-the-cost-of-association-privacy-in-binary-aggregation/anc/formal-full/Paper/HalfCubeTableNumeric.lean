import Paper.HalfCubeTable
import Paper.IntegerThresholdTable
import Paper.HalfCubeGain
import Paper.HalfCubeJoint
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Complex.ExponentialBounds

set_option autoImplicit false
set_option maxHeartbeats 600000

namespace Paper

private theorem choose64_32 : Nat.choose 64 32 = 1832624140942590534 := by
  rw [Nat.choose_eq_factorial_div_factorial (by decide : (32 : ℕ) ≤ 64)]
  norm_num [Nat.factorial_succ, Nat.factorial_zero]

private noncomputable def halfCube65GainFromRatio (R : ℝ) : ℝ :=
  (R - 1) / (R + 1) * (1832624140942590534 / 18446744073709551616)

private theorem halfCube65GainFromRatio_mono {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) :
    halfCube65GainFromRatio a ≤ halfCube65GainFromRatio b := by
  have hb : 0 ≤ b := ha.trans hab
  unfold halfCube65GainFromRatio
  apply mul_le_mul_of_nonneg_right _ (by norm_num)
  apply (div_le_div_iff₀ (by positivity : 0 < a + 1) (by positivity : 0 < b + 1)).2
  nlinarith only [hab]

private theorem halfCube65GainFromRatio_eq {ε : ℝ} (hε : 0 ≤ ε)
    (hOdd : Odd 65) (t : Fin 65) :
    (halfCubeMask hε hOdd).gain t = halfCube65GainFromRatio (Real.exp ε) := by
  rw [halfCubeMask_gain_central_binomial hε 32 hOdd t, show Nat.choose (2 * 32) 32 =
    1832624140942590534 from choose64_32]
  norm_num [halfCubeKappa, halfCube65GainFromRatio]

private theorem budget_exp_interval (k : ℕ) :
    (2.7182818283 : ℝ) ^ k ≤ Real.exp (k : ℝ) ∧
      Real.exp (k : ℝ) ≤ (2.7182818286 : ℝ) ^ k := by
  have hExp : Real.exp (k : ℝ) = (Real.exp 1) ^ k := by
    simpa only [mul_one] using Real.exp_natCast_mul k 1
  rw [hExp]
  exact ⟨pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _,
    pow_le_pow_left₀ (Real.exp_pos _).le Real.exp_one_lt_d9.le _⟩

private theorem directInversionErrorFactor_antitone {T : ℕ} {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) :
    directInversionErrorFactor T b ≤ directInversionErrorFactor T a := by
  unfold directInversionErrorFactor
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_right (one_div_le_one_div_of_le (pow_pos ha _) (pow_le_pow_left₀ ha.le hab _)) _

private theorem halfCubeTable65_rounding_of_ratioEnclosures (k : ℕ) (t : Fin 65) {L U : ℝ}
    (hPositive : 0 < halfCube65GainFromRatio ((2.7182818283 : ℝ) ^ k))
    (hLower : L < directInversionErrorFactor 65 (halfCube65GainFromRatio ((2.7182818286 : ℝ) ^ k)))
    (hUpper : directInversionErrorFactor 65 (halfCube65GainFromRatio ((2.7182818283 : ℝ) ^ k)) < U) :
    directInversionErrorFactor 65 ((halfCubeMask (Nat.cast_nonneg k : 0 ≤ (k : ℝ)) (by decide : Odd 65)).gain t)
      ∈ Set.Ioo L U := by
  rw [halfCube65GainFromRatio_eq]
  obtain ⟨hb, hB⟩ := budget_exp_interval k
  have hlo := halfCube65GainFromRatio_mono (by positivity) hb
  have hhi := halfCube65GainFromRatio_mono (Real.exp_pos _).le hB
  exact ⟨hLower.trans_le (directInversionErrorFactor_antitone (hPositive.trans_le hlo) hhi),
    (directInversionErrorFactor_antitone hPositive hlo).trans_lt hUpper⟩

theorem halfCubeTable65_error_budgetOne (t : Fin 65) :
    directInversionErrorFactor 65 ((halfCubeMask (by norm_num : 0 ≤ (1 : ℝ)) (by decide : Odd 65)).gain t)
      ∈ Set.Ioo (3641 / 2000) (3643 / 2000) := by
  exact halfCubeTable65_rounding_of_ratioEnclosures 1 t
    (by norm_num [halfCube65GainFromRatio])
    (by norm_num [halfCube65GainFromRatio, directInversionErrorFactor])
    (by norm_num [halfCube65GainFromRatio, directInversionErrorFactor])

theorem halfCubeTable65_error_budgetTwo (t : Fin 65) :
    directInversionErrorFactor 65 ((halfCubeMask (by norm_num : 0 ≤ (2 : ℝ)) (by decide : Odd 65)).gain t)
      ∈ Set.Ioo (1335 / 2000) (1337 / 2000) := by
  exact halfCubeTable65_rounding_of_ratioEnclosures 2 t
    (by norm_num [halfCube65GainFromRatio])
    (by norm_num [halfCube65GainFromRatio, directInversionErrorFactor])
    (by norm_num [halfCube65GainFromRatio, directInversionErrorFactor])

theorem halfCubeTable65_error_budgetFour (t : Fin 65) :
    directInversionErrorFactor 65 ((halfCubeMask (by norm_num : 0 ≤ (4 : ℝ)) (by decide : Odd 65)).gain t)
      ∈ Set.Ioo (829 / 2000) (831 / 2000) := by
  exact halfCubeTable65_rounding_of_ratioEnclosures 4 t
    (by norm_num [halfCube65GainFromRatio])
    (by norm_num [halfCube65GainFromRatio, directInversionErrorFactor])
    (by norm_num [halfCube65GainFromRatio, directInversionErrorFactor])

private theorem halfCubeKappa_mono_ratio {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    (x - 1) / (x + 1) ≤ (y - 1) / (y + 1) := by
  have hy : 0 ≤ y := hx.trans hxy
  apply (div_le_div_iff₀ (by positivity : 0 < x + 1) (by positivity : 0 < y + 1)).2
  nlinarith only [hxy]

private theorem halfCubeKappaFour_enclosure :
    0.9640275 ≤ halfCubeKappa 4 ∧ halfCubeKappa 4 ≤ 0.9640277 := by
  obtain ⟨hL, hU⟩ := budget_exp_interval 4
  change (2.7182818283 : ℝ) ^ 4 ≤ Real.exp 4 at hL
  change Real.exp 4 ≤ (2.7182818286 : ℝ) ^ 4 at hU
  unfold halfCubeKappa
  exact ⟨(by norm_num : (0.9640275 : ℝ) ≤
      (((2.7182818283 : ℝ) ^ 4) - 1) / (((2.7182818283 : ℝ) ^ 4) + 1)).trans
      (halfCubeKappa_mono_ratio (by positivity) hL),
    (halfCubeKappa_mono_ratio (Real.exp_pos _).le hU).trans (by norm_num)⟩

private theorem halfCubeLimitCorrelationFour_enclosure :
    0.42009 < halfCubeLimitCorrelation 4 ∧ halfCubeLimitCorrelation 4 < 0.420095 := by
  obtain ⟨hK₀, hK₁⟩ := halfCubeKappaFour_enclosure
  have hKlo : (0.9640275 : ℝ) ^ 2 ≤ halfCubeKappa 4 ^ 2 :=
    pow_le_pow_left₀ (by norm_num) hK₀ _
  have hKhi : halfCubeKappa 4 ^ 2 ≤ (0.9640277 : ℝ) ^ 2 :=
    pow_le_pow_left₀ (halfCubeKappa_nonneg (by norm_num)) hK₁ _
  have hPlo : (3.141592653 : ℝ) ≤ Real.pi :=
    (by norm_num : (3.141592653 : ℝ) ≤ 3.14159265358979323846).trans Real.pi_gt_d20.le
  have hPhi : Real.pi ≤ (3.141592654 : ℝ) :=
    Real.pi_lt_d20.le.trans (by norm_num)
  have hden : 0 < Real.pi - halfCubeKappa 4 ^ 2 := by
    nlinarith only [hPlo, hKhi]
  rw [halfCubeLimitCorrelation_closed_form 4 (by norm_num)]
  constructor
  · apply (lt_div_iff₀ hden).2
    calc
      _ ≤ (0.42009 : ℝ) * (3.141592654 - (0.9640275 : ℝ) ^ 2) :=
        mul_le_mul_of_nonneg_left (sub_le_sub hPhi hKlo) (by norm_num)
      _ < (0.9640275 : ℝ) ^ 2 := by norm_num
      _ ≤ _ := hKlo
  · apply (div_lt_iff₀ hden).2
    calc
      _ ≤ (0.9640277 : ℝ) ^ 2 := hKhi
      _ < (0.420095 : ℝ) * (3.141592653 - (0.9640277 : ℝ) ^ 2) := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left (sub_le_sub hPlo hKhi) (by norm_num)

theorem halfCubeTable_limitAccuracy_budgetFour :
    1 / 2 + Real.arcsin (halfCubeLimitCorrelation 4) / Real.pi ∈ Set.Ioo 0.63795 0.63805 := by
  let r := halfCubeLimitCorrelation 4
  obtain ⟨hrL, hrU⟩ := halfCubeLimitCorrelationFour_enclosure
  change 0.42009 < r at hrL
  change r < 0.420095 at hrU
  have hrSin : Real.sin (Real.arcsin r) = r := Real.sin_arcsin (by linarith) (by linarith)
  have hSinL : Real.sin 0.4334 < r := by
    have hs := Real.sin_lt_sub_cube_add_pow_five (by norm_num : (0 : ℝ) < 0.4334)
    exact hs.trans ((by norm_num : (0.4334 : ℝ) - 0.4334 ^ 3 / 6 + 0.4334 ^ 5 / 120 < 0.42009).trans hrL)
  have hSinU : r < Real.sin 0.433693 := by
    have hs := Real.sin_gt_sub_cube (by norm_num : (0 : ℝ) < 0.433693)
    exact hrU.trans ((by norm_num : (0.420095 : ℝ) < 0.433693 - 0.433693 ^ 3 / 6).trans hs)
  have hAngL : (0.4334 : ℝ) < Real.arcsin r := by
    have hx : (0.4334 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    exact (Real.strictMonoOn_sin.lt_iff_lt hx (Real.arcsin_mem_Icc r)).1 (by rw [hrSin]; exact hSinL)
  have hAngU : Real.arcsin r < (0.433693 : ℝ) := by
    have hx : (0.433693 : ℝ) ∈ Set.Icc (-(Real.pi / 2)) (Real.pi / 2) :=
      ⟨by linarith [Real.pi_pos], by linarith [Real.pi_gt_three]⟩
    exact (Real.strictMonoOn_sin.lt_iff_lt (Real.arcsin_mem_Icc r) hx).1 (by rw [hrSin]; exact hSinU)
  have hPlo : (3.141592653 : ℝ) ≤ Real.pi :=
    (by norm_num : (3.141592653 : ℝ) ≤ 3.14159265358979323846).trans Real.pi_gt_d20.le
  have hPhi : Real.pi ≤ (3.141592654 : ℝ) :=
    Real.pi_lt_d20.le.trans (by norm_num)
  have hLo : (0.13795 : ℝ) < Real.arcsin r / Real.pi := (lt_div_iff₀ Real.pi_pos).2 (by
    calc
      _ ≤ (0.13795 : ℝ) * 3.141592654 := mul_le_mul_of_nonneg_left hPhi (by norm_num)
      _ < (0.4334 : ℝ) := by norm_num
      _ < _ := hAngL)
  have hHi : Real.arcsin r / Real.pi < (0.13805 : ℝ) := (div_lt_iff₀ Real.pi_pos).2 (by
    calc
      _ < (0.433693 : ℝ) := hAngU
      _ < (0.13805 : ℝ) * 3.141592653 := by norm_num
      _ ≤ _ := mul_le_mul_of_nonneg_left hPlo (by norm_num))
  exact ⟨by linarith only [hLo], by linarith only [hHi]⟩

private def table65LevelCount (j : Fin 66) : ℕ :=
  Nat.factorial 65 / (Nat.factorial j.val * Nat.factorial (65 - j.val))

private theorem table65LevelCount_eq (j : Fin 66) :
    table65LevelCount j = Nat.choose 65 j.val := by
  exact (Nat.choose_eq_factorial_div_factorial (Nat.lt_succ_iff.mp j.isLt)).symm

private def table65LevelScore (j : Fin 66) : ℤ := 2 * (j.val : ℤ) - 65

private def table65UniformCount := ∑ j : Fin 66, table65LevelCount j

private def table65UniformScore := ∑ j : Fin 66, (table65LevelCount j : ℤ) * table65LevelScore j

private def table65UpperCount (k : ℕ) := ∑ j : Fin 66, if k ≤ j.val then table65LevelCount j else 0

private def table65UpperScore (k : ℕ) :=
  ∑ j : Fin 66, if k ≤ j.val then (table65LevelCount j : ℤ) * table65LevelScore j else 0

set_option maxRecDepth 8192 in
private theorem table65UniformCount_exact : table65UniformCount = 36893488147419103232 := by decide

set_option maxRecDepth 8192 in
private theorem table65UniformScore_exact : table65UniformScore = 0 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperCount_35 : table65UpperCount 35 = 11439651770105528986 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperScore_35 : table65UpperScore 35 = 105318720684472582560 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperCount_36 : table65UpperCount 36 = 8430545464834883770 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperScore_36 : table65UpperScore 36 = 90273189158119356480 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperCount_39 : table65UpperCount 39 = 2509354774046274170 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperScore_39 : table65UpperScore 39 = 39101260453267914720 := by decide

private theorem table65_thresholdSum (R : ℝ) (k : ℕ) (f : Fin 66 → ℝ) :
    (∑ j, (Nat.choose 65 j.val : ℝ) * integerThresholdLevelWeight R k j * f j) =
      (∑ j, (table65LevelCount j : ℝ) * f j) +
        (R - 1) * ∑ j, if k ≤ j.val then (table65LevelCount j : ℝ) * f j else 0 := by
  have h (j : Fin 66) :
      (Nat.choose 65 j.val : ℝ) * integerThresholdLevelWeight R k j * f j =
        (table65LevelCount j : ℝ) * f j + (R - 1) *
          (if k ≤ j.val then (table65LevelCount j : ℝ) * f j else 0) := by
    rw [← table65LevelCount_eq]
    by_cases hj : k ≤ j.val
    · simp only [integerThresholdLevelWeight, ite_eq_left hj]
      ring
    · simp only [integerThresholdLevelWeight, ite_eq_right hj, mul_one, mul_zero, add_zero]
  simp only [h, Finset.sum_add_distrib, ← Finset.mul_sum]

private noncomputable def table65MeanFromCounts (R M S : ℝ) : ℝ :=
  (R - 1) * S / (36893488147419103232 + (R - 1) * M)

private theorem table65MeanFromCounts_eq (R : ℝ) (k : ℕ) :
    integerThresholdMeanScore 65 R k =
      table65MeanFromCounts R (table65UpperCount k : ℝ) (table65UpperScore k : ℝ) := by
  have hD : integerThresholdLevelDenom 65 R k =
      (table65UniformCount : ℝ) + (R - 1) * (table65UpperCount k : ℝ) := by
    unfold integerThresholdLevelDenom table65UniformCount table65UpperCount
    push_cast
    simpa only [mul_one] using table65_thresholdSum R k (fun _ => 1)
  have hN : integerThresholdLevelNumer 65 R k =
      (table65UniformScore : ℝ) + (R - 1) * (table65UpperScore k : ℝ) := by
    unfold integerThresholdLevelNumer table65UniformScore table65UpperScore table65LevelScore
    push_cast
    simpa only [Int.cast_ofNat_Int, Int.cast_natCast] using
      table65_thresholdSum R k (fun j => 2 * (j.val : ℝ) - 65)
  rw [integerThresholdMeanScore, hD, hN, table65UniformCount_exact, table65UniformScore_exact]
  simp only [table65MeanFromCounts, Int.cast_zero, zero_add, Nat.cast_ofNat]

private theorem table65MeanFromCounts_mono {R A M S : ℝ}
    (hR : 1 ≤ R) (hRA : R ≤ A) (hM : 0 ≤ M) (hS : 0 ≤ S) :
    table65MeanFromCounts R M S ≤ table65MeanFromCounts A M S := by
  have h₁ : 0 ≤ R - 1 := sub_nonneg.mpr hR
  have h₂ : 0 ≤ A - 1 := sub_nonneg.mpr (hR.trans hRA)
  unfold table65MeanFromCounts
  apply (div_le_div_iff₀ (by positivity) (by positivity)).2
  nlinarith only [mul_nonneg (mul_nonneg hS (sub_nonneg.mpr hRA)) (by norm_num : (0 : ℝ) ≤ 36893488147419103232)]

/-- The selected threshold has the stated rounded error and minimizes inversion error among
integer thresholds with positive gain. -/
noncomputable def integerThresholdTable65Certificate (eps k : ℕ) (lower upper : ℝ) (t : Fin 65) : Prop :=
  let R := Real.exp (eps : ℝ)
  let hR : 1 ≤ R := Real.one_le_exp_iff.2 (by positivity)
  let best := integerThresholdMask 65 R hR k
  directInversionErrorFactor 65 (best.gain t) ∈ Set.Ioo lower upper ∧
    (∀ j, (integerThresholdMask 65 R hR j).gain t ≤ best.gain t) ∧
    (∀ j, 0 < (integerThresholdMask 65 R hR j).gain t →
      directInversionErrorFactor 65 (best.gain t) ≤
        directInversionErrorFactor 65 ((integerThresholdMask 65 R hR j).gain t))

private theorem tableFactor_minimizer_of_gain_maximizer (gain : ℕ → ℝ) (k : ℕ)
    (h : ∀ j, gain j ≤ gain k) :
    ∀ j, 0 < gain j → directInversionErrorFactor 65 (gain k) ≤ directInversionErrorFactor 65 (gain j) :=
  fun j hj => directInversionErrorFactor_antitone (T := 65) hj (h j)

set_option maxRecDepth 8192 in
private theorem table65_thresholdCertificate (eps k : ℕ) {M S lower upper : ℝ}
    (hM : 0 ≤ M) (hS : 0 ≤ S)
    (hsum : ∀ R, integerThresholdMeanScore 65 R k = table65MeanFromCounts R M S)
    (hRatioLo : 1 ≤ (2.7182818283 : ℝ) ^ eps)
    (hLeft : 2 * (k : ℝ) - 67 ≤ table65MeanFromCounts ((2.7182818283 : ℝ) ^ eps) M S)
    (hRight : table65MeanFromCounts ((2.7182818286 : ℝ) ^ eps) M S ≤ 2 * (k : ℝ) - 65)
    (hPos : 0 < table65MeanFromCounts ((2.7182818283 : ℝ) ^ eps) M S / 65)
    (hLo : lower < directInversionErrorFactor 65 (table65MeanFromCounts ((2.7182818286 : ℝ) ^ eps) M S / 65))
    (hHi : directInversionErrorFactor 65 (table65MeanFromCounts ((2.7182818283 : ℝ) ^ eps) M S / 65) < upper)
    (t : Fin 65) : integerThresholdTable65Certificate eps k lower upper t := by
  let R := Real.exp (eps : ℝ)
  have hR : 1 ≤ R := Real.one_le_exp_iff.2 (by positivity)
  obtain ⟨heL, heU⟩ := budget_exp_interval eps
  have hmeanL := table65MeanFromCounts_mono hRatioLo heL hM hS
  have hmeanU := table65MeanFromCounts_mono hR heU hM hS
  let g := fun j => (integerThresholdMask 65 R hR j).gain t
  have hgain : g k = table65MeanFromCounts R M S / 65 := by
    simp only [g, integerThresholdMask_gain_eq_meanScore, hsum, Nat.cast_ofNat]
  have hlo := div_le_div_of_nonneg_right hmeanL (by norm_num : (0 : ℝ) ≤ 65)
  have hhi := div_le_div_of_nonneg_right hmeanU (by norm_num : (0 : ℝ) ≤ 65)
  have hband : directInversionErrorFactor 65 (g k) ∈ Set.Ioo lower upper := by
    rw [hgain]
    exact ⟨hLo.trans_le (directInversionErrorFactor_antitone (hPos.trans_le hlo) hhi),
      (directInversionErrorFactor_antitone hPos hlo).trans_lt hHi⟩
  have hg (j : ℕ) : g j ≤ g k := by
    simp only [g, integerThresholdMask_gain_eq_meanScore]
    apply div_le_div_of_nonneg_right _ (by norm_num)
    apply integerThresholdMeanScore_optimal_of_bracket hR k j
    · rw [hsum]
      calc
        _ = 2 * (k : ℝ) - 67 := by
          norm_num only [Nat.cast_ofNat]
          ring
        _ ≤ _ := hLeft.trans hmeanL
    · rw [hsum]
      simpa only [Nat.cast_ofNat] using hmeanU.trans hRight
  exact ⟨hband, hg, tableFactor_minimizer_of_gain_maximizer g k hg⟩

theorem integerThresholdTable65_budgetOne (t : Fin 65) :
    integerThresholdTable65Certificate 1 35 (3165 / 2000) (3167 / 2000) t := by
  apply table65_thresholdCertificate 1 35 (M := 11439651770105528986) (S := 105318720684472582560)
  · norm_num
  · norm_num
  · intro R
    norm_num only [table65MeanFromCounts_eq, table65UpperCount_35, table65UpperScore_35]
  · norm_num
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts, directInversionErrorFactor]
  · norm_num [table65MeanFromCounts, directInversionErrorFactor]

theorem integerThresholdTable65_budgetTwo (t : Fin 65) :
    integerThresholdTable65Certificate 2 36 (797 / 2000) (799 / 2000) t := by
  apply table65_thresholdCertificate 2 36 (M := 8430545464834883770) (S := 90273189158119356480)
  · norm_num
  · norm_num
  · intro R
    norm_num only [table65MeanFromCounts_eq, table65UpperCount_36, table65UpperScore_36]
  · norm_num
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts, directInversionErrorFactor]
  · norm_num [table65MeanFromCounts, directInversionErrorFactor]

theorem integerThresholdTable65_budgetFour (t : Fin 65) :
    integerThresholdTable65Certificate 4 39 (209 / 2000) (211 / 2000) t := by
  apply table65_thresholdCertificate 4 39 (M := 2509354774046274170) (S := 39101260453267914720)
  · norm_num
  · norm_num
  · intro R
    norm_num only [table65MeanFromCounts_eq, table65UpperCount_39, table65UpperScore_39]
  · norm_num
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts]
  · norm_num [table65MeanFromCounts, directInversionErrorFactor]
  · norm_num [table65MeanFromCounts, directInversionErrorFactor]

private def table65LevelSecondDefect (j : Fin 66) : ℤ := table65LevelScore j ^ 2 - 65

private def table65UniformSecondDefect :=
  ∑ j : Fin 66, (table65LevelCount j : ℤ) * table65LevelSecondDefect j

private def table65UpperSecondDefect (k : ℕ) :=
  ∑ j : Fin 66, if k ≤ j.val then (table65LevelCount j : ℤ) * table65LevelSecondDefect j else 0

set_option maxRecDepth 8192 in
private theorem table65UniformSecondDefect_exact : table65UniformSecondDefect = 0 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperSecondDefect_35 : table65UpperSecondDefect 35 = 421274882737890330240 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperSecondDefect_36 : table65UpperSecondDefect 36 = 541639134948716138880 := by decide

set_option maxRecDepth 8192 in
private theorem table65UpperSecondDefect_39 : table65UpperSecondDefect 39 = 469215125439214976640 := by decide

private noncomputable def threshold65SecondMomentDefect {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (t : Fin 65) : ℝ :=
  let q := integerThresholdMask 65 R hR k
  (∑ y, q.weight y * ((cubeSignSum y)^2 - 65)) - 65 * 64 * (q.gain t)^2

private theorem threshold65SecondMomentDefect_scaled {R : ℝ} (hR : 1 ≤ R) (k : ℕ) (t : Fin 65) :
    let M := (table65UpperCount k : ℝ)
    let S := (table65UpperScore k : ℝ)
    let J := (table65UpperSecondDefect k : ℝ)
    let N : ℝ := 36893488147419103232
    let Z := N + (R - 1) * M
    threshold65SecondMomentDefect hR k t * Z ^ 2 =
      (R - 1) * (J * N + (J * M - (64 / 65) * S ^ 2) * (R - 1)) := by
  let M := (table65UpperCount k : ℝ)
  let S := (table65UpperScore k : ℝ)
  let J := (table65UpperSecondDefect k : ℝ)
  let N : ℝ := 36893488147419103232
  let Z := N + (R - 1) * M
  have hZ : 0 < Z := by
    unfold Z N
    have hsub : 0 ≤ R - 1 := sub_nonneg.mpr hR
    positivity
  have hD : integerThresholdLevelDenom 65 R k = Z := by
    have h : integerThresholdLevelDenom 65 R k =
        (table65UniformCount : ℝ) + (R - 1) * (table65UpperCount k : ℝ) := by
      unfold integerThresholdLevelDenom table65UniformCount table65UpperCount
      push_cast
      simpa only [mul_one] using table65_thresholdSum R k (fun _ => 1)
    simpa only [Z, N, M, table65UniformCount_exact, Nat.cast_ofNat] using h
  have hNumer :
      (∑ j : Fin 66, (Nat.choose 65 j.val : ℝ) * integerThresholdLevelWeight R k j *
        ((2 * (j.val : ℝ) - 65)^2 - 65)) = (R - 1) * J := by
    have hv := table65_thresholdSum R k (fun j => (2 * (j.val : ℝ) - 65)^2 - 65)
    have hU : (∑ j : Fin 66, (table65LevelCount j : ℝ) * ((2 * (j.val : ℝ) - 65)^2 - 65)) = 0 := by
      have he : (table65UniformSecondDefect : ℝ) = 0 := by exact_mod_cast table65UniformSecondDefect_exact
      unfold table65UniformSecondDefect table65LevelSecondDefect table65LevelScore at he
      push_cast at he
      simpa only [Int.cast_ofNat_Int, Int.cast_natCast] using he
    have hT : (∑ j : Fin 66, if k ≤ j.val then
        (table65LevelCount j : ℝ) * ((2 * (j.val : ℝ) - 65)^2 - 65) else 0) = J := by
      unfold J table65UpperSecondDefect table65LevelSecondDefect table65LevelScore
      push_cast
      rfl
    rwa [hU, hT, zero_add] at hv
  have hG : (integerThresholdMask 65 R hR k).gain t = ((R - 1) * S / Z) / 65 := by
    rw [integerThresholdMask_gain_eq_meanScore, table65MeanFromCounts_eq]
    simp only [table65MeanFromCounts, M, S, Z, N, Nat.cast_ofNat]
  let q := integerThresholdMask 65 R hR k
  change ((∑ y, q.weight y * (cubeSignSum y ^ 2 - 65)) -
    65 * 64 * (q.gain t)^2) * Z ^ 2 = _
  dsimp only [q]
  rw [integerThresholdMask_expect_score hR k (fun u => u ^ 2 - 65), hD]
  simp only [Nat.cast_ofNat]
  rw [hNumer, hG]
  field_simp [hZ.ne']
  unfold Z
  ring

private theorem table65_thresholdSecondMoment_ne (eps k : ℕ) (heps : 0 < eps) (t : Fin 65)
    {M : ℕ} {S J : ℤ} (hM : table65UpperCount k = M) (hS : table65UpperScore k = S)
    (hJ : table65UpperSecondDefect k = J)
    (hLin : (J : ℝ) * 36893488147419103232 +
      ((J : ℝ) * (M : ℝ) - (64 / 65) * (S : ℝ) ^ 2) * (Real.exp (eps : ℝ) - 1) ≠ 0) :
    threshold65SecondMomentDefect (Real.one_le_exp_iff.2 (by positivity : 0 ≤ (eps : ℝ))) k t ≠ 0 := by
  let R := Real.exp (eps : ℝ)
  have hR : 1 ≤ R := Real.one_le_exp_iff.2 (by positivity)
  have hx : 0 < R - 1 := sub_pos.2 (Real.one_lt_exp_iff.2 (by exact_mod_cast heps))
  intro hzero
  change threshold65SecondMomentDefect hR k t = 0 at hzero
  have hs := threshold65SecondMomentDefect_scaled hR k t
  simp only [hzero, zero_mul, hM, hS, hJ] at hs
  exact (mul_ne_zero hx.ne' hLin) hs.symm

theorem integerThresholdTable65_budgetOne_secondMoment_mismatch (t : Fin 65) :
    let R := Real.exp 1
    let q := integerThresholdMask 65 R (Real.one_le_exp_iff.2 (by norm_num)) 35
    (∑ y, q.weight y * ((cubeSignSum y)^2 - 65)) ≠ 65 * 64 * (q.gain t)^2 := by
  dsimp only
  intro h
  have hCert := table65_thresholdSecondMoment_ne 1 35 (by decide) t
    table65UpperCount_35 table65UpperScore_35 table65UpperSecondDefect_35 (by
      obtain ⟨hL, hU⟩ := budget_exp_interval 1
      norm_num at hL hU ⊢
      exact ne_of_gt (by linarith only [hL, hU]))
  exact hCert (sub_eq_zero.mpr h)

theorem integerThresholdTable65_budgetTwo_secondMoment_mismatch (t : Fin 65) :
    let R := Real.exp 2
    let q := integerThresholdMask 65 R (Real.one_le_exp_iff.2 (by norm_num)) 36
    (∑ y, q.weight y * ((cubeSignSum y)^2 - 65)) ≠ 65 * 64 * (q.gain t)^2 := by
  dsimp only
  intro h
  have hCert := table65_thresholdSecondMoment_ne 2 36 (by decide) t
    table65UpperCount_36 table65UpperScore_36 table65UpperSecondDefect_36 (by
      obtain ⟨hL, hU⟩ := budget_exp_interval 2
      norm_num at hL hU ⊢
      exact ne_of_lt (by linarith only [hL, hU]))
  exact hCert (sub_eq_zero.mpr h)

theorem integerThresholdTable65_budgetFour_secondMoment_mismatch (t : Fin 65) :
    let R := Real.exp 4
    let q := integerThresholdMask 65 R (Real.one_le_exp_iff.2 (by norm_num)) 39
    (∑ y, q.weight y * ((cubeSignSum y)^2 - 65)) ≠ 65 * 64 * (q.gain t)^2 := by
  dsimp only
  intro h
  have hCert := table65_thresholdSecondMoment_ne 4 39 (by decide) t
    table65UpperCount_39 table65UpperScore_39 table65UpperSecondDefect_39 (by
      obtain ⟨hL, hU⟩ := budget_exp_interval 4
      norm_num at hL hU ⊢
      exact ne_of_lt (by linarith only [hL, hU]))
  exact hCert (sub_eq_zero.mpr h)

end Paper
