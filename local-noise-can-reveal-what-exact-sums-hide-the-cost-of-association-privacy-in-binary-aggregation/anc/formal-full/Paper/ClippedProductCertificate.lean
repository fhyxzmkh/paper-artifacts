import Paper.ClippedProductArithmetic
import Paper.BaselineClipGain
import Paper.FeedbackProduct
import Paper.HalfCubeTable
import Paper.ScalarRisk.Channel
import Mathlib.Analysis.Complex.ExponentialBounds

open scoped BigOperators

set_option autoImplicit false

namespace Paper

open ScalarRisk

variable {T : ℕ}

noncomputable def clipInputGain (num den : ℕ) : ℝ := (num : ℝ) / den

private theorem clipInputGain_bounds {num den : ℕ} (hnd : num < den) :
    0 ≤ clipInputGain num den ∧ clipInputGain num den < 1 := by
  have hd : 0 < (den : ℝ) := by exact_mod_cast (Nat.zero_lt_of_lt hnd)
  exact ⟨by unfold clipInputGain; positivity,
    (div_lt_one hd).2 (by exact_mod_cast hnd)⟩

def clipProductFull (T den : ℕ) : ℕ := den^T * 2^T

private theorem clipProductFull_pos {T den : ℕ} (hd : 0 < den) : 0 < (clipProductFull T den : ℝ) := by
  unfold clipProductFull
  positivity

private noncomputable def referenceClipProduct (T : ℕ) {num den : ℕ} (hnd : num < den) : MaskLaw T :=
  productMask (fun _ => clipInputGain num den)
    (fun _ => ⟨(clipInputGain_bounds hnd).1, (clipInputGain_bounds hnd).2.le⟩)

theorem referenceClipProduct_weight {num den : ℕ} (hnd : num < den) (u : Row T) :
    (referenceClipProduct T hnd).weight u =
      (clipRawNumerator T (den-num) (den+num) (layerIndex u).val : ℝ) / clipProductFull T den := by
  let neg := negativeCoordinates u
  let k := (layerIndex u).val
  have hneg : neg.card = k := rfl
  have hk : k ≤ T := Nat.le_of_lt_succ (layerIndex u).isLt
  have hd : (den : ℝ) ≠ 0 := by exact_mod_cast (Nat.zero_lt_of_lt hnd).ne'
  let f (t : Fin T) := if u t = true then truthProb (clipInputGain num den)
    else 1 - truthProb (clipInputGain num den)
  have hbit (t : Fin T) : f t =
      if t ∈ neg then ((den-num : ℕ) : ℝ) / (2*den) else ((den+num : ℕ) : ℝ) / (2*den) := by
    cases hu : u t
    · simp [f, neg, negativeCoordinates, hu, truthProb, clipInputGain]
      push_cast [Nat.cast_sub hnd.le]
      field_simp [hd]
      ring
    · simp [f, neg, negativeCoordinates, hu, truthProb, clipInputGain]
      field_simp [hd]
  have hA : (Finset.univ.filter (fun t => t ∈ neg)) = neg := by simp
  have hB : (Finset.univ.filter (fun t => ¬ t ∈ neg)) = negᶜ := by ext t; simp
  change (∏ t, f t) = ((clipRawNumerator T (den-num) (den+num) k : ℕ) : ℝ) / clipProductFull T den
  simp_rw [hbit]
  rw [Finset.prod_ite, hA, hB, Finset.prod_const, Finset.prod_const, Finset.card_compl,
    Fintype.card_fin, hneg, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk]
  unfold clipRawNumerator clipProductFull
  push_cast
  rw [mul_pow, mul_comm ((2 : ℝ)^T)]

private noncomputable def clipUnnormalized (T num den A B : ℕ) (u : Row T) : ℝ :=
  (clipInteger A B (clipRawNumerator T (den-num) (den+num) (layerIndex u).val) : ℝ) /
    clipProductFull T den

private theorem clipUnnormalized_pos {T num den A B : ℕ} (hd : 0 < den) (hA : 0 < A)
    (u : Row T) : 0 < clipUnnormalized T num den A B u := by
  unfold clipUnnormalized
  apply div_pos _ (clipProductFull_pos hd)
  have h : 0 < clipInteger A B (clipRawNumerator T (den-num) (den+num) (layerIndex u).val) :=
    hA.trans_le (le_max_left _ _)
  exact_mod_cast h

/-- The frozen finite clipping operation with integer lower and upper cutoffs. -/
noncomputable def table2ClippedMask (T num den A B : ℕ)
    (hd : 0 < den) (hA : 0 < A) : MaskLaw T := by
  let a := clipUnnormalized T num den A B
  have ha (u : Row T) : 0 < a u := clipUnnormalized_pos hd hA u
  have hsum : 0 < ∑ u, a u := Finset.sum_pos (fun u _ => ha u) Finset.univ_nonempty
  exact ⟨fun u => a u / ∑ v, a v, fun u => div_nonneg (ha u).le hsum.le, by
    rw [← Finset.sum_div, div_self hsum.ne']⟩

private theorem cast_clipIntegerError (A B u : ℕ) :
    (clipIntegerError A B u : ℝ) = |(clipInteger A B u : ℝ) - (u : ℝ)| := by
  by_cases h : u ≤ clipInteger A B u
  · have h' : (u : ℝ) ≤ clipInteger A B u := by exact_mod_cast h
    unfold clipIntegerError
    rw [Nat.sub_eq_zero_of_le h, zero_add, Nat.cast_sub h, abs_of_nonneg (sub_nonneg.mpr h')]
  · have h₁ : clipInteger A B u ≤ u := Nat.le_of_not_ge h
    have h₂ : (clipInteger A B u : ℝ) ≤ u := by exact_mod_cast h₁
    unfold clipIntegerError
    rw [Nat.sub_eq_zero_of_le h₁, add_zero, Nat.cast_sub h₁, abs_of_nonpos (sub_nonpos.mpr h₂)]
    ring

theorem table2ClippedMask_TV_le {T num den A B : ℕ} (hnd : num < den) (hA : 0 < A) :
    TV (table2ClippedMask T num den A B (Nat.zero_lt_of_lt hnd) hA).weight
      (referenceClipProduct T hnd).weight ≤
      (clippedRawL1Numerator T (den-num) (den+num) A B : ℝ) / clipProductFull T den := by
  let a := clipUnnormalized T num den A B
  let p := referenceClipProduct T hnd
  have ha (u : Row T) : 0 < a u := clipUnnormalized_pos (Nat.zero_lt_of_lt hnd) hA u
  have hsum : 0 < ∑ u, a u := Finset.sum_pos (fun u _ => ha u) Finset.univ_nonempty
  have hd : 0 < (clipProductFull T den : ℝ) := clipProductFull_pos (Nat.zero_lt_of_lt hnd)
  change TV (fun u => a u / ∑ v, a v) p.weight ≤ _
  refine (TV_normalized_le_L1 p.weight a p.mass (fun u => (ha u).le) hsum).trans_eq ?_
  have he (u : Row T) : |a u - p.weight u| =
      (clipIntegerError A B (clipRawNumerator T (den-num) (den+num) (layerIndex u).val) : ℝ) /
        (clipProductFull T den : ℝ) := by
    unfold a clipUnnormalized p
    rw [referenceClipProduct_weight, ← sub_div, abs_div, abs_of_pos hd, cast_clipIntegerError]
  simp_rw [he]
  rw [← Finset.sum_div, sum_by_layers (fun k =>
    (clipIntegerError A B (clipRawNumerator T (den-num) (den+num) k.val) : ℝ))]
  rw [Fin.sum_univ_eq_sum_range (fun i =>
    (T.choose i : ℝ) * (clipIntegerError A B (clipRawNumerator T (den-num) (den+num) i) : ℝ))]
  unfold clippedRawL1Numerator
  push_cast
  rfl

private theorem table2ClippedMask_pure {T num den A B : ℕ} (hd : 0 < den) (hA : 0 < A)
    (hAB : A ≤ B) {ε : ℝ} (hRatio : (B : ℝ) ≤ Real.exp ε * (A : ℝ)) :
    PureLDP (table2ClippedMask T num den A B hd hA).channel ε := by
  let a := clipUnnormalized T num den A B
  have ha (u : Row T) : 0 < a u := clipUnnormalized_pos hd hA u
  have hsum : 0 < ∑ u, a u := Finset.sum_pos (fun u _ => ha u) Finset.univ_nonempty
  have hFull : 0 < (clipProductFull T den : ℝ) := clipProductFull_pos hd
  apply ((table2ClippedMask T num den A B hd hA).channel_pureLDP_iff ε).2
  intro u v
  change a u / (∑ w, a w) ≤ Real.exp ε * (a v / (∑ w, a w))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hsum.le
  unfold a clipUnnormalized
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ hFull.le
  have hU : (clipInteger A B (clipRawNumerator T (den-num) (den+num) (layerIndex u).val) : ℝ) ≤ B := by
    exact_mod_cast (max_le hAB (min_le_left _ _) :
      clipInteger A B (clipRawNumerator T (den-num) (den+num) (layerIndex u).val) ≤ B)
  have hL : (A : ℝ) ≤ clipInteger A B (clipRawNumerator T (den-num) (den+num) (layerIndex v).val) := by
    exact_mod_cast (le_max_left A (min B (clipRawNumerator T (den-num) (den+num) (layerIndex v).val)))
  exact hU.trans (hRatio.trans (mul_le_mul_of_nonneg_left hL (Real.exp_nonneg _)))

/-- Feasibility and the direct-inversion MSE of the original finite clipped law. -/
def Table2ClippedCertificate (n T eps num den A B : ℕ) (hd : 0 < den) (hA : 0 < A) (upper : ℝ) : Prop :=
  let q := table2ClippedMask T num den A B hd hA
  Calibrated q.channel q.gain ∧ PureLDP q.channel eps ∧ Dfb q n ≤ 1/2^40 ∧
    ∀ (x : Matrix n T) (t : Fin T), loss q.channel x t (fun k => invertGain n (q.gain t) (k t)) ≤ upper

/-- The integer cutoffs from the original replication code. -/
def clippedOriginalLower (T num den center rNum rDen : ℕ) : ℕ :=
  clipRawNumerator T (den-num) (den+num) center * rDen / rNum + 1

def clippedOriginalUpper (T num den center rNum rDen : ℕ) : ℕ :=
  clipRawNumerator T (den-num) (den+num) center * rNum / rDen

theorem clippedRatio_of_rational {eps A B R S : ℕ} (hS : 0 < S)
    (hCross : S*B ≤ R*A) (hEstimate : (R : ℝ) / S ≤ (2.7182818283 : ℝ)^eps) :
    (B : ℝ) ≤ Real.exp eps * (A : ℝ) := by
  have hS' : (0 : ℝ) < S := by exact_mod_cast hS
  have hE : (2.7182818283 : ℝ)^eps ≤ Real.exp eps := by
    rw [show (eps : ℝ) = (eps : ℝ)*1 by ring, Real.exp_natCast_mul]
    exact pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le _
  calc
    _ ≤ ((R : ℝ) / S) * A := by
      rw [div_mul_eq_mul_div]
      apply (le_div_iff₀ hS').2
      rw [mul_comm (B : ℝ)]
      exact_mod_cast hCross
    _ ≤ _ := mul_le_mul_of_nonneg_right (hEstimate.trans hE) (Nat.cast_nonneg _)

theorem table2ClippedCertificate_of_rawL1 {n T eps num den A B : ℕ}
    (hn : 0 < n) (hT : 0 < T) (hnd : num < den) (hA : 0 < A) (hAB : A ≤ B)
    {gFloor upper : ℝ}
    (hRatio : (B : ℝ) ≤ Real.exp eps * (A : ℝ))
    (hL1 : (2*n*2^40) * clippedRawL1Numerator T (den-num) (den+num) A B ≤ clipProductFull T den)
    (hFloor : gFloor ≤ clipInputGain num den - 1/((n : ℝ)*2^40)) (hg : 0 < gFloor)
    (hRisk : ((T : ℝ)/n) * directInversionErrorFactor T gFloor ≤ upper) :
    Table2ClippedCertificate n T eps num den A B (Nat.zero_lt_of_lt hnd) hA upper := by
  let hd := Nat.zero_lt_of_lt hnd
  let q := table2ClippedMask T num den A B hd hA
  let p := referenceClipProduct T hnd
  have qPos (u : Row T) : 0 < q.weight u :=
    div_pos (clipUnnormalized_pos hd hA u)
      (Finset.sum_pos (fun v _ => clipUnnormalized_pos hd hA v) Finset.univ_nonempty)
  let v := TV q.weight p.weight
  have hTv : v ≤
      (clippedRawL1Numerator T (den-num) (den+num) A B : ℝ) / clipProductFull T den :=
    table2ClippedMask_TV_le hnd hA
  have hFull : 0 < (clipProductFull T den : ℝ) := clipProductFull_pos hd
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  have hL1' : (2*(n : ℝ)*2^40) * (clippedRawL1Numerator T (den-num) (den+num) A B : ℝ) ≤
      clipProductFull T den := by exact_mod_cast hL1
  have hRatioTV : (2*(n : ℝ)*2^40) * v ≤ 1 := by
    refine (mul_le_mul_of_nonneg_left hTv (by positivity)).trans ?_
    rw [← mul_div_assoc]
    exact (div_le_one hFull).2 hL1'
  have hV2 : 2*v ≤ 1/((n : ℝ)*2^40) := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hRatioTV]
  have hVn : 2*((n : ℝ)*v) ≤ (1 : ℝ)/2^40 := by
    apply (le_div_iff₀ (by positivity)).2
    nlinarith only [hRatioTV]
  have hp : Dfb p n = 0 := productMask_Dfb_eq_zero _ _ (fun _ => (clipInputGain_bounds hnd).2)
  have hGain (t : Fin T) : gFloor ≤ q.gain t := by
    have hb := (abs_le.mp (MaskLaw.gain_abs_sub_le_rowTV q p t)).1
    change -(2*v) ≤ q.gain t - p.gain t at hb
    have he : p.gain t = clipInputGain num den := productMask_gain _ _ t
    rw [he] at hb
    linarith only [hFloor, hV2, hb]
  have hPos (t : Fin T) : 0 < q.gain t := hg.trans_le (hGain t)
  have hCal := (q.channel_calibrated_iff q.gain).2 fun t => ⟨hPos t, rfl⟩
  refine ⟨hCal, table2ClippedMask_pure hd hA hAB hRatio,
    (Dfb_le_rowTV q p qPos hp).trans hVn, ?_⟩
  intro x t
  rw [column_loss_eq_scalar hCal, invertGain_squaredError_eq_tableFactor hn hT (hPos t).ne']
  refine (mul_le_mul_of_nonneg_left ?_ (by positivity)).trans hRisk
  unfold directInversionErrorFactor
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact sub_le_sub_right (one_div_le_one_div_of_le (pow_pos hg _) (pow_le_pow_left₀ hg.le (hGain t) _)) _

end Paper
