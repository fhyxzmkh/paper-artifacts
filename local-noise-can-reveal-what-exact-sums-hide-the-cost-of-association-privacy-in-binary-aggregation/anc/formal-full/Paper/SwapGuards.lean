import Paper.SwapAggregateLog
import Paper.SwapOrder

set_option autoImplicit false

open Set

namespace Paper

variable {T : ℕ}

def fourSwappedRows (I : Finset (Fin T)) (a b : Row T) : Fin 4 → Row T :=
  ![a, b, exchangeRow I a b, exchangeRow I b a]

noncomputable def fourSwappedMass (Q : Channel T) (I : Finset (Fin T)) (a b : Row T) :
    Fin 4 → Row T → ℝ := fun i => Q.weight (fourSwappedRows I a b i)

theorem fourSwappedCharacteristic (Q : Channel T) (θ : Fin T → ℝ) (I : Finset (Fin T))
    (a b : Row T) (i : Fin 4) (s : ℝ) :
    projectionCharacteristic (fourSwappedMass Q I a b i) (rowProjection θ) s =
      scaledRowCharacteristic Q θ (fourSwappedRows I a b i) s := by
  rw [scaledRowCharacteristic_eq]
  rfl

private theorem D_ge_zero (Q : Channel T) (n : ℕ) : 0 ≤ D Q n := by
  let x : Matrix n T := fun _ _ => false
  have h := (D_le_iff Q n (D Q n)).1 le_rfl x x rfl
  rwa [show TV (releaseMass Q x) (releaseMass Q x) = 0 from (TV_eq_zero_iff _ _).2 rfl] at h

private theorem aggregateRowLog_repeatedPair (Q : Channel T) (θ : Fin T → ℝ)
    (m r : ℕ) (a b c : Row T) (u : ℝ) :
    aggregateRowLog Q θ (repeatedPair m r a b c) u =
      (m : ℂ) * (Complex.log (scaledRowCharacteristic Q θ a u) +
        Complex.log (scaledRowCharacteristic Q θ b u)) +
      (r : ℂ) * Complex.log (scaledRowCharacteristic Q θ c u) := by
  unfold aggregateRowLog
  simpa only [nsmul_eq_mul] using
    sum_repeatedPair m r a b c (fun v => Complex.log (scaledRowCharacteristic Q θ v u))

theorem swap_characteristic_guards (Q : Channel T) (θ : Fin T → ℝ)
    (I : Finset (Fin T)) (a b : Row T) {n : ℕ} (hn : 2 ≤ n)
    {B S : ℝ} (hB : 0 ≤ B) (_hS : 0 < S) (hSB : S^2 * B ≤ 1)
    (hMom : ∀ x, ∑ y, Q.weight x y * (rowProjection θ y)^2 ≤ B)
    (hD : D Q n ≤ 1/8) :
    (∀ i, ∀ u ∈ Icc 0 (swapTestFrequency n * S),
      projectionCharacteristic (fourSwappedMass Q I a b i) (rowProjection θ) u ∈ Complex.slitPlane) ∧
    (∀ i, ∀ u ∈ Icc 0 (swapTestFrequency n * S),
      1/2 ≤ ‖projectionCharacteristic (fourSwappedMass Q I a b i) (rowProjection θ) u‖) ∧
    ∀ s ∈ Icc 0 S, ‖((n : ℂ)/2) * twoPairGap
      (fun i => Complex.log (projectionCharacteristic (fourSwappedMass Q I a b i)
        (rowProjection θ) (swapTestFrequency n * s)))‖ ≤ 12 * D Q n := by
  have hnR : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < (n : ℝ) := by linarith
  have hfreq : 0 < swapTestFrequency n := by unfold swapTestFrequency; positivity
  have hscale (s : ℝ) : (n : ℝ) * ((swapTestFrequency n * s)^2 * B / 2) = s^2 * B / 2 := by
    unfold swapTestFrequency
    have hSqrt : 0 < Real.sqrt (n : ℝ) := Real.sqrt_pos.2 hn₀
    rw [mul_pow, inv_pow, Real.sq_sqrt hn₀.le]
    field_simp
  have hsmall (s : ℝ) (hs : s ∈ Icc 0 S) : (swapTestFrequency n * s)^2 * B / 2 ≤ 1/2 := by
    have hss := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hs.1 hs.2 2) hB
    have hNon : 0 ≤ (swapTestFrequency n * s)^2 * B / 2 := by positivity
    have hw := hscale s
    have hc := mul_le_mul_of_nonneg_right hnR hNon
    linarith
  have hre (x : Row T) (u : ℝ) (hu : u ∈ Icc 0 (swapTestFrequency n * S)) :
      1/2 ≤ (scaledRowCharacteristic Q θ x u).re := by
    let s := u / swapTestFrequency n
    have hs : s ∈ Icc 0 S :=
      ⟨div_nonneg hu.1 hfreq.le, (div_le_iff₀ hfreq).2 (by simpa only [mul_comm] using hu.2)⟩
    have hu' : u = swapTestFrequency n * s := by unfold s; field_simp
    have h := (mul_le_mul_of_nonneg_left (hMom x) (by positivity : 0 ≤ u^2/2))
    have hc := hsmall s hs
    rw [← hu'] at hc
    have hl := scaledRowCharacteristic_re_lower Q θ x u
    linarith
  refine ⟨?_, ?_, ?_⟩
  · intro i u hu
    rw [fourSwappedCharacteristic]
    exact Complex.mem_slitPlane_iff.mpr (Or.inl ((by norm_num : (0 : ℝ) < 1/2).trans_le (hre _ _ hu)))
  · intro i u hu
    rw [fourSwappedCharacteristic]
    exact (hre _ _ hu).trans (Complex.re_le_norm _)
  · intro s hs
    let m := n/2
    let r := n%2
    have hnr : 2*m+r = n := by unfold m r; omega
    let x := repeatedPair m r a b a
    let y := repeatedPair m r (exchangeRow I a b) (exchangeRow I b a) a
    let Θ (t : Fin T) := swapTestFrequency n * θ t
    have he : counts x = counts y := repeatedPair_exchange_counts m r I a b a
    have hD' : D Q (2*m+r) ≤ 1/8 := by rwa [hnr]
    have hR (v : Row T) (w : ℝ) (hw : w ∈ Icc 0 S) :
        0 < (scaledRowCharacteristic Q Θ v w).re := by
      have he' : scaledRowCharacteristic Q Θ v w =
          scaledRowCharacteristic Q θ v (swapTestFrequency n * w) := by
        unfold scaledRowCharacteristic Θ
        congr 2
        funext t
        ring
      rw [he']
      exact (by norm_num : (0 : ℝ) < 1/2).trans_le
        (hre v _ ⟨mul_nonneg hfreq.le hw.1, mul_le_mul_of_nonneg_left hw.2 hfreq.le⟩)
    have hY (w : ℝ) (hw : w ∈ Icc 0 S) :
        (1/2 : ℝ) ≤ ‖aggregateCharacteristic Q (fun t => w * Θ t) y‖ := by
      have he' : (fun t => w * Θ t) = fun t => (swapTestFrequency n * w) * θ t := by
        funext t
        unfold Θ
        ring
      rw [he']
      have hl := aggregateCharacteristic_modulus_lower Q y θ (swapTestFrequency n * w) B
        (fun i => hMom (y i)) ((hsmall w hw).trans (by norm_num))
      have hW := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hw.1 hw.2 2) hB
      refine le_trans ?_ hl
      rw [hnr, hscale]
      linarith
    have hLg := (aggregateRowLog_sameTotals Q Θ x y he hD'
      (fun i w hw => hR (x i) w hw) (fun i w hw => hR (y i) w hw) hY s hs).2
    rw [show D Q (2*m+r) = D Q n from congrArg (D Q) hnr] at hLg
    have hCommon (v : Row T) : scaledRowCharacteristic Q Θ v s =
        scaledRowCharacteristic Q θ v (swapTestFrequency n * s) := by
      unfold scaledRowCharacteristic Θ
      congr 2
      funext t
      ring
    simp only [x, y, aggregateRowLog_repeatedPair, hCommon] at hLg
    let L := twoPairGap (fun i => Complex.log (projectionCharacteristic (fourSwappedMass Q I a b i)
      (rowProjection θ) (swapTestFrequency n * s)))
    have hL : ‖(m : ℂ) * L‖ ≤ 6 * D Q n := by
      unfold L twoPairGap
      simp only [fourSwappedCharacteristic,
        show fourSwappedRows I a b 0 = a from rfl,
        show fourSwappedRows I a b 1 = b from rfl,
        show fourSwappedRows I a b 2 = exchangeRow I a b from rfl,
        show fourSwappedRows I a b 3 = exchangeRow I b a from rfl]
      convert hLg using 2
      ring
    change ‖((n : ℂ) / 2) * L‖ ≤ _
    simp only [norm_mul, norm_div, Complex.norm_natCast, Complex.norm_ofNat] at hL ⊢
    have hnm : (n : ℝ) / 2 ≤ 2 * (m : ℝ) := by
      have hnm' : n ≤ 4*m := by unfold m; omega
      have h : (n : ℝ) ≤ 4 * (m : ℝ) := by exact_mod_cast hnm'
      linarith
    nlinarith [mul_le_mul_of_nonneg_right hnm (norm_nonneg L)]

end Paper
