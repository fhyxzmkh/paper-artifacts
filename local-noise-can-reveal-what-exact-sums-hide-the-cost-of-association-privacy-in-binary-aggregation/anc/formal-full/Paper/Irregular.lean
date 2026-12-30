import Paper.Cube
import Paper.Testing
import Paper.Decision

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

/-- Posterior density relative to uniformly random inputs. The zero-mass branch has density zero. -/
noncomputable def posteriorDensity (Q : Channel T) (y x : Row T) : ℝ :=
  Q.weight x y / uniformAverage Q y

noncomputable def posteriorBias (Q : Channel T) (t : Fin T) (y : Row T) : ℝ :=
  uniformMean (fun x => posteriorDensity Q y x * sign (x t))

noncomputable def posteriorVarianceBound (ε : ℝ) : ℝ :=
  (Real.exp ε - 1) ^ 2 / (4 * Real.exp ε)

private theorem rowCard_pos : 0 < (Fintype.card (Row T) : ℝ) := by
  rw [cube_card, Nat.cast_pow, Nat.cast_ofNat]
  positivity

theorem uniformAverage_nonneg (Q : Channel T) (y : Row T) : 0 ≤ uniformAverage Q y := by
  unfold uniformAverage
  exact div_nonneg (Finset.sum_nonneg fun x _ => Q.nonneg x y) rowCard_pos.le

theorem uniformAverage_sum (Q : Channel T) : ∑ y, uniformAverage Q y = 1 := by
  unfold uniformAverage
  rw [← Finset.sum_div, Finset.sum_comm]
  simp only [Q.mass, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self rowCard_pos.ne'

theorem posteriorDensity_normalized (Q : Channel T) (y : Row T)
    (hy : 0 < uniformAverage Q y) : uniformMean (posteriorDensity Q y) = 1 := by
  have hmass : ∑ x, Q.weight x y = uniformAverage Q y * (Fintype.card (Row T) : ℝ) := by
    unfold uniformAverage
    rw [div_mul_cancel₀ _ rowCard_pos.ne']
  unfold uniformMean posteriorDensity
  rw [← Finset.sum_div, hmass]
  field_simp [rowCard_pos.ne', hy.ne']

theorem posteriorDensity_range (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (y : Row T) (hy : 0 < uniformAverage Q y) :
    ∃ a : ℝ, ∀ x, a ≤ posteriorDensity Q y x ∧ posteriorDensity Q y x ≤ Real.exp ε * a := by
  classical
  obtain ⟨x₀, _, hx₀⟩ := Finset.exists_min_image Finset.univ (posteriorDensity Q y)
    (Finset.univ_nonempty : (Finset.univ : Finset (Row T)).Nonempty)
  refine ⟨posteriorDensity Q y x₀, fun x => ⟨hx₀ x (Finset.mem_univ x), ?_⟩⟩
  unfold posteriorDensity
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hQ x x₀ y) hy.le

/-- Sharp bound on the variance of a normalized density constrained to one interval. -/
theorem uniformMean_centeredSq_le_of_ratio (f : Row T → ℝ) (R a : ℝ)
    (hR : 0 < R) (hmean : uniformMean f = 1)
    (hrange : ∀ x, a ≤ f x ∧ f x ≤ R * a) :
    uniformMean (fun x => (f x - 1) ^ 2) ≤ (R - 1) ^ 2 / (4 * R) := by
  have hN : 0 < (Fintype.card (Row T) : ℝ) := rowCard_pos
  have hsum : ∑ x, f x = (Fintype.card (Row T) : ℝ) := by
    simpa only [one_mul] using (div_eq_iff hN.ne').1 hmean
  have hbound (x : Row T) : (f x - 1) ^ 2 ≤
      (a + R * a - 2) * f x + (1 - a * (R * a)) := by
    nlinarith only [mul_nonneg (sub_nonneg.2 (hrange x).1) (sub_nonneg.2 (hrange x).2)]
  have hs := Finset.sum_le_sum (s := Finset.univ) fun x _ => hbound x
  simp only [Finset.sum_add_distrib, ← Finset.mul_sum, hsum, Finset.sum_const,
    Finset.card_univ, nsmul_eq_mul] at hs
  have hm : uniformMean (fun x => (f x - 1) ^ 2) ≤ (1 - a) * (R * a - 1) := by
    apply (div_le_iff₀ hN).2
    linarith only [hs, show
      (a + R * a - 2) * (Fintype.card (Row T) : ℝ) +
          (Fintype.card (Row T) : ℝ) * (1 - a * (R * a)) =
        (1 - a) * (R * a - 1) * (Fintype.card (Row T) : ℝ) by ring]
  apply hm.trans
  apply (le_div_iff₀ (mul_pos (by norm_num) hR)).2
  nlinarith only [sq_nonneg (2 * R * a - (R + 1))]

theorem posteriorDensity_centeredSq_le (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (y : Row T) (hy : 0 < uniformAverage Q y) :
    uniformMean (fun x => (posteriorDensity Q y x - 1) ^ 2) ≤ posteriorVarianceBound ε := by
  obtain ⟨a, ha⟩ := posteriorDensity_range Q hQ y hy
  exact uniformMean_centeredSq_le_of_ratio _ _ a (Real.exp_pos ε)
    (posteriorDensity_normalized Q y hy) ha

private theorem sum_singleton_sign (t : Fin T) : ∑ x : Row T, sign (x t) = 0 := by
  have hs := walshChar_orthogonal ({t} : Finset (Fin T)) ∅
  simpa only [walshChar_singleton, walshChar_empty, mul_one,
    ite_eq_right ((Finset.singleton_nonempty t).ne_empty)] using hs

theorem posteriorBias_eq_singleton (Q : Channel T) (t : Fin T) (y : Row T) :
    posteriorBias Q t y = walshCoeff (fun x => posteriorDensity Q y x - 1) {t} := by
  simp only [posteriorBias, uniformMean, walshCoeff, rawWalsh, walshChar_singleton,
    sub_mul, Finset.sum_sub_distrib, one_mul, sum_singleton_sign, sub_zero]

theorem posteriorBias_point_energy (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (y : Row T) : ∑ t, posteriorBias Q t y ^ 2 ≤ posteriorVarianceBound ε := by
  classical
  by_cases hy : uniformAverage Q y = 0
  · simp only [posteriorBias, posteriorDensity, hy, div_zero, zero_mul, uniformMean,
      Finset.sum_const_zero, zero_div, zero_pow (by decide : (2 : ℕ) ≠ 0)]
    unfold posteriorVarianceBound
    positivity
  let f := fun x => posteriorDensity Q y x - 1
  let s := Finset.univ.image fun t : Fin T => ({t} : Finset (Fin T))
  calc
    _ = ∑ I ∈ s, walshCoeff f I ^ 2 := by
      unfold s
      rw [Finset.sum_image Finset.singleton_injective.injOn]
      simp only [posteriorBias_eq_singleton, f]
    _ ≤ ∑ I, walshCoeff f I ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => sq_nonneg _)
    _ = uniformMean (fun x => f x ^ 2) := walsh_parseval f
    _ ≤ _ := posteriorDensity_centeredSq_le Q hQ y
      (lt_of_le_of_ne (uniformAverage_nonneg Q y) (Ne.symm hy))

noncomputable def posteriorCoordinateEnergy (Q : Channel T) (t : Fin T) : ℝ :=
  ∑ y, uniformAverage Q y * posteriorBias Q t y ^ 2

theorem posteriorCoordinateEnergy_sum_le (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε) :
    ∑ t, posteriorCoordinateEnergy Q t ≤ posteriorVarianceBound ε := by
  unfold posteriorCoordinateEnergy
  rw [Finset.sum_comm]
  simp_rw [← Finset.mul_sum]
  calc
    _ ≤ ∑ y, uniformAverage Q y * posteriorVarianceBound ε :=
      Finset.sum_le_sum fun y _ => mul_le_mul_of_nonneg_left
        (posteriorBias_point_energy Q hQ y) (uniformAverage_nonneg Q y)
    _ = _ := by rw [← Finset.sum_mul, uniformAverage_sum, one_mul]

theorem exists_posteriorCoordinateEnergy_le (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (hT : 0 < T) : ∃ t, posteriorCoordinateEnergy Q t ≤ posteriorVarianceBound ε / (T : ℝ) := by
  have : Nonempty (Fin T) := ⟨⟨0, hT⟩⟩
  by_contra! h
  have hs := Finset.sum_lt_sum_of_nonempty (s := (Finset.univ : Finset (Fin T)))
    Finset.univ_nonempty (fun t _ => h t)
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hT
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] at hs
  rw [mul_div_cancel₀ _ hT'] at hs
  exact (not_lt_of_ge (posteriorCoordinateEnergy_sum_le Q hQ)) hs

/-- The one-report affinity for two opposite tilts is bounded by one minus the bias energy. -/
theorem affinity_opposite_tilts_lower {α : Type*} [Fintype α] (p b : α → ℝ)
    (hp : ∀ y, 0 ≤ p y) (hpm : ∑ y, p y = 1)
    (hb : ∀ y, b y ∈ Set.Icc (-1 : ℝ) 1) :
    1 - ∑ y, p y * b y ^ 2 ≤
      affinity (fun y => p y * (1 + b y)) (fun y => p y * (1 - b y)) := by
  have ht (y : α) : p y * (1 - b y ^ 2) ≤
      Real.sqrt (p y * (1 + b y)) * Real.sqrt (p y * (1 - b y)) := by
    have hplus : 0 ≤ 1 + b y := by linarith [(hb y).1]
    have hminus : 0 ≤ 1 - b y := by linarith [(hb y).2]
    have hsq : 0 ≤ 1 - b y ^ 2 := by nlinarith only [mul_nonneg hplus hminus]
    have hs : 1 - b y ^ 2 ≤ Real.sqrt (1 - b y ^ 2) := by
      apply Real.le_sqrt_of_sq_le
      nlinarith [mul_nonneg hsq (sq_nonneg (b y))]
    rw [Real.sqrt_mul (hp y), Real.sqrt_mul (hp y), mul_mul_mul_comm,
      ← sq, Real.sq_sqrt (hp y), ← Real.sqrt_mul hplus,
      show (1 + b y) * (1 - b y) = 1 - b y ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left hs (hp y)
  unfold affinity
  have hs := Finset.sum_le_sum (s := Finset.univ) fun y _ => ht y
  simpa only [mul_sub, mul_one, Finset.sum_sub_distrib, hpm] using hs

theorem posteriorBias_mem_Icc (Q : Channel T) (t : Fin T) (y : Row T) :
    posteriorBias Q t y ∈ Set.Icc (-1 : ℝ) 1 := by
  by_cases hy : uniformAverage Q y = 0
  · simp [posteriorBias, posteriorDensity, uniformMean, hy]
  · apply abs_le.mp
    have hcard : 0 < (Fintype.card (Row T) : ℝ) := rowCard_pos
    have hnorm := posteriorDensity_normalized Q y (lt_of_le_of_ne (uniformAverage_nonneg Q y)
      (Ne.symm hy))
    have hsum : ∑ x, posteriorDensity Q y x = (Fintype.card (Row T) : ℝ) := by
      simpa only [one_mul] using (div_eq_iff hcard.ne').1 hnorm
    unfold posteriorBias uniformMean
    rw [abs_div, abs_of_nonneg hcard.le]
    apply (div_le_iff₀ hcard).2
    rw [one_mul, ← hsum]
    calc
      _ ≤ ∑ x, |posteriorDensity Q y x * sign (x t)| := Finset.abs_sum_le_sum_abs _ _
      _ = _ := by
        apply Finset.sum_congr rfl
        intro x _
        have hx : 0 ≤ posteriorDensity Q y x :=
          div_nonneg (Q.nonneg x y) (uniformAverage_nonneg Q y)
        rw [abs_mul, abs_of_nonneg hx]
        cases x t <;> simp [sign]

noncomputable def tiltedInputMass (t : Fin T) (θ : ℝ) (x : Row T) : ℝ :=
  (1 + θ * sign (x t)) / (Fintype.card (Row T) : ℝ)

theorem tiltedInputMass_nonneg (t : Fin T) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (x : Row T) : 0 ≤ tiltedInputMass t θ x := by
  unfold tiltedInputMass
  apply div_nonneg _ rowCard_pos.le
  cases x t <;> norm_num [sign] <;>
    linarith [hθ.1, hθ.2]

theorem tiltedInputMass_sum (t : Fin T) (θ : ℝ) : ∑ x, tiltedInputMass t θ x = 1 := by
  unfold tiltedInputMass
  rw [← Finset.sum_div, Finset.sum_add_distrib, ← Finset.mul_sum, sum_singleton_sign,
    mul_zero, add_zero, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
  exact div_self rowCard_pos.ne'

noncomputable def tiltedOutputMass (Q : Channel T) (t : Fin T) (θ : ℝ) (y : Row T) : ℝ :=
  ∑ x, tiltedInputMass t θ x * Q.weight x y

theorem tiltedOutputMass_nonneg (Q : Channel T) (t : Fin T) {θ : ℝ}
    (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) (y : Row T) : 0 ≤ tiltedOutputMass Q t θ y :=
  Finset.sum_nonneg fun x _ => mul_nonneg (tiltedInputMass_nonneg t hθ x) (Q.nonneg x y)

theorem tiltedOutputMass_sum (Q : Channel T) (t : Fin T) (θ : ℝ) :
    ∑ y, tiltedOutputMass Q t θ y = 1 := by
  unfold tiltedOutputMass
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, Q.mass, mul_one, tiltedInputMass_sum]

private theorem posteriorDensity_mul_average (Q : Channel T) (y x : Row T) :
    posteriorDensity Q y x * uniformAverage Q y = Q.weight x y := by
  by_cases hy : uniformAverage Q y = 0
  · have hs : ∑ z, Q.weight z y = 0 := by
      have hm : ∑ z, Q.weight z y =
          uniformAverage Q y * (Fintype.card (Row T) : ℝ) :=
        (div_mul_cancel₀ _ rowCard_pos.ne').symm
      simpa only [hy, zero_mul] using hm
    rw [hy, mul_zero, (Finset.sum_eq_zero_iff_of_nonneg (fun z _ => Q.nonneg z y)).1
      hs x (Finset.mem_univ x)]
  · exact div_mul_cancel₀ _ hy

theorem tiltedOutputMass_eq (Q : Channel T) (t : Fin T) (θ : ℝ) (y : Row T) :
    tiltedOutputMass Q t θ y = uniformAverage Q y * (1 + θ * posteriorBias Q t y) := by
  have hsum : (∑ x, θ * (posteriorDensity Q y x * sign (x t))) *
      uniformAverage Q y = ∑ x, θ * (Q.weight x y * sign (x t)) := by
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    rw [show θ * (posteriorDensity Q y x * sign (x t)) * uniformAverage Q y =
        θ * ((posteriorDensity Q y x * uniformAverage Q y) * sign (x t)) by ring,
      posteriorDensity_mul_average]
  calc
    _ = uniformAverage Q y +
        (∑ x, θ * (Q.weight x y * sign (x t))) / (Fintype.card (Row T) : ℝ) := by
      unfold tiltedOutputMass uniformAverage tiltedInputMass
      simp only [Finset.sum_div, ← Finset.sum_add_distrib]
      apply Finset.sum_congr rfl
      intro x _
      ring
    _ = _ := by
      rw [← hsum, ← Finset.mul_sum]
      unfold posteriorBias uniformMean
      ring

theorem opposite_endpoint_output_affinity (Q : Channel T) (t : Fin T) :
    1 - posteriorCoordinateEnergy Q t ≤
      affinity (tiltedOutputMass Q t 1) (tiltedOutputMass Q t (-1)) := by
  have hp : tiltedOutputMass Q t 1 = fun y => uniformAverage Q y * (1 + posteriorBias Q t y) :=
    funext fun y => by rw [tiltedOutputMass_eq, one_mul]
  have hq : tiltedOutputMass Q t (-1) = fun y => uniformAverage Q y * (1 - posteriorBias Q t y) :=
    funext fun y => by rw [tiltedOutputMass_eq, neg_one_mul, sub_eq_add_neg]
  rw [hp, hq]
  exact affinity_opposite_tilts_lower (uniformAverage Q) (posteriorBias Q t)
    (uniformAverage_nonneg Q) (uniformAverage_sum Q) (posteriorBias_mem_Icc Q t)

section FiniteRisk

variable {n : ℕ}

private noncomputable def endpointRawMass (t : Fin T) (b : Bool) (x : Matrix n T) : ℝ :=
  ∏ i, tiltedInputMass t (sign b) (x i)

private noncomputable def endpointReportMass (Q : Channel T) (t : Fin T) (b : Bool)
    (y : Matrix n T) : ℝ :=
  ∏ i, tiltedOutputMass Q t (sign b) (y i)

private theorem sign_mem_Icc (b : Bool) : sign b ∈ Set.Icc (-1 : ℝ) 1 := by
  cases b <;> norm_num [sign, Set.mem_Icc]

private theorem endpointRawMass_nonneg (t : Fin T) (b : Bool) (x : Matrix n T) :
    0 ≤ endpointRawMass t b x :=
  Finset.prod_nonneg fun i _ => tiltedInputMass_nonneg t (sign_mem_Icc b) (x i)

private theorem endpointReportMass_nonneg (Q : Channel T) (t : Fin T) (b : Bool)
    (y : Matrix n T) : 0 ≤ endpointReportMass Q t b y :=
  Finset.prod_nonneg fun i _ => tiltedOutputMass_nonneg Q t (sign_mem_Icc b) (y i)

private theorem endpointRawMass_sum (t : Fin T) (b : Bool) :
    ∑ x : Matrix n T, endpointRawMass t b x = 1 := by
  unfold endpointRawMass
  rw [← Fintype.prod_sum]
  simp only [tiltedInputMass_sum, Finset.prod_const_one]

private theorem endpointReportMass_sum (Q : Channel T) (t : Fin T) (b : Bool) :
    ∑ y : Matrix n T, endpointReportMass Q t b y = 1 := by
  unfold endpointReportMass
  rw [← Fintype.prod_sum]
  simp only [tiltedOutputMass_sum, Finset.prod_const_one]

private theorem endpointRawMass_eq_zero (t : Fin T) (b : Bool) (x : Matrix n T)
    (h : ¬ ∀ i, x i t = b) : endpointRawMass t b x = 0 := by
  push Not at h
  obtain ⟨i, hi⟩ := h
  apply Finset.prod_eq_zero (Finset.mem_univ i)
  cases b <;> cases hsign : x i t <;> simp_all [tiltedInputMass, sign]

private theorem endpointReportMass_eq_sum (Q : Channel T) (t : Fin T) (b : Bool)
    (y : Matrix n T) :
    endpointReportMass Q t b y = ∑ x, endpointRawMass t b x * outputWeight Q x y := by
  classical
  unfold endpointReportMass tiltedOutputMass endpointRawMass outputWeight
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.prod_mul_distrib]

private theorem fractionPos_eq_endpoint (hn : 0 < n) (x : Matrix n T) (t : Fin T) (b : Bool)
    (h : ∀ i, x i t = b) : fractionPos x t = if b then 1 else 0 := by
  have hn' : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  cases b <;> simp [fractionPos, countPos, h, hn']

private theorem endpointRisk_le_worstLoss (Q : Channel T) (t : Fin T) (b : Bool)
    (hn : 0 < n) (d : JointDecoder n T) :
    ∑ y : Matrix n T, endpointReportMass Q t b y *
        (d t (counts y) - (if b then 1 else 0)) ^ 2 ≤ worstLoss Q d := by
  calc
    _ = ∑ x : Matrix n T, endpointRawMass t b x * ∑ y : Matrix n T, outputWeight Q x y *
        (d t (counts y) - (if b then 1 else 0)) ^ 2 := by
      simp only [endpointReportMass_eq_sum, Finset.sum_mul]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro x _
      simp only [Finset.mul_sum, mul_assoc]
    _ = ∑ x : Matrix n T, endpointRawMass t b x * loss Q x t (d t) := by
      apply Finset.sum_congr rfl
      intro x _
      by_cases h : ∀ i, x i t = b
      · rw [loss, expect_eq_sum_outputWeight, fractionPos_eq_endpoint hn x t b h]
      · simp only [endpointRawMass_eq_zero t b x h, zero_mul]
    _ ≤ ∑ x : Matrix n T, endpointRawMass t b x * worstLoss Q d := by
      exact Finset.sum_le_sum fun x _ => mul_le_mul_of_nonneg_left
        (loss_le_worstLoss Q d x t) (endpointRawMass_nonneg t b x)
    _ = _ := by rw [← Finset.sum_mul, endpointRawMass_sum, one_mul]

private theorem endpointAffinity_pow (Q : Channel T) (t : Fin T) (n : ℕ) :
    affinity (endpointReportMass Q t true : Matrix n T → ℝ) (endpointReportMass Q t false) =
      affinity (tiltedOutputMass Q t 1) (tiltedOutputMass Q t (-1)) ^ n := by
  unfold endpointReportMass
  rw [affinity_product (fun _ : Fin n => tiltedOutputMass Q t (sign true))
    (fun _ : Fin n => tiltedOutputMass Q t (sign false))
    (fun _ => tiltedOutputMass_nonneg Q t (sign_mem_Icc true))
    (fun _ => tiltedOutputMass_nonneg Q t (sign_mem_Icc false))]
  simp [sign]

/-- A finite joint-risk bound for every pure LDP channel, with no output assumptions. -/
theorem jointRisk_lower_of_pureLDP (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (hn : 0 < n) (hT : 0 < T) (hTC : posteriorVarianceBound ε < (T : ℝ)) :
    (1 - Real.sqrt (1 - (1 - posteriorVarianceBound ε / (T : ℝ)) ^ (2 * n))) / 4
      ≤ jointRisk n Q := by
  obtain ⟨t, ht⟩ := exists_posteriorCoordinateEnergy_le Q hQ hT
  let p : Matrix n T → ℝ := endpointReportMass Q t true
  let q : Matrix n T → ℝ := endpointReportMass Q t false
  have hbase : 0 ≤ 1 - posteriorVarianceBound ε / (T : ℝ) :=
    sub_nonneg.2 ((div_le_one (by exact_mod_cast hT)).2 hTC.le)
  have hpower : (1 - posteriorVarianceBound ε / (T : ℝ)) ^ n ≤ affinity p q := by
    rw [endpointAffinity_pow Q t n]
    exact pow_le_pow_left₀ hbase
      ((sub_le_sub_left ht 1).trans (opposite_endpoint_output_affinity Q t)) n
  have hsquare : (1 - posteriorVarianceBound ε / (T : ℝ)) ^ (2 * n) ≤ affinity p q ^ 2 := by
    rw [Nat.mul_comm 2 n, pow_mul]
    exact pow_le_pow_left₀ (pow_nonneg hbase _) hpower _
  have hTV := (TV_le_sqrt_one_sub_affinity_sq p q (endpointReportMass_nonneg Q t true)
    (endpointReportMass_nonneg Q t false) (endpointReportMass_sum Q t true)
    (endpointReportMass_sum Q t false)).trans (Real.sqrt_le_sqrt (sub_le_sub_left hsquare 1))
  apply le_ciInf
  intro d
  have htwo := twoPoint_squaredRisk_lower p q (fun y => d t (counts y)) 1 0
    (endpointReportMass_nonneg Q t true) (endpointReportMass_nonneg Q t false)
    (endpointReportMass_sum Q t true) (endpointReportMass_sum Q t false)
  have htrue := endpointRisk_le_worstLoss Q t true hn d
  have hfalse := endpointRisk_le_worstLoss Q t false hn d
  norm_num at htwo htrue hfalse
  change _ ≤ worstLoss Q d
  linarith only [htwo, htrue, hfalse, hTV]

end FiniteRisk

private theorem tilt_multiplier_lower (Q : Channel T) (t : Fin T) (θ : ℝ) (y : Row T) :
    1 - |θ| ≤ 1 + θ * posteriorBias Q t y := by
  have hb := abs_le.mpr (posteriorBias_mem_Icc Q t y)
  have h := mul_le_of_le_one_right (abs_nonneg θ) hb
  rw [← abs_mul] at h
  linarith only [h, neg_abs_le (θ * posteriorBias Q t y)]

/-- Finite Fisher information for the one-parameter tilted report law. -/
noncomputable def tiltedReportInformation (Q : Channel T) (t : Fin T) (θ : ℝ) : ℝ :=
  ∑ y, (uniformAverage Q y * posteriorBias Q t y) ^ 2 / tiltedOutputMass Q t θ y

theorem tiltedReportInformation_le (Q : Channel T) (t : Fin T) {θ : ℝ} (hθ : |θ| < 1) :
    tiltedReportInformation Q t θ ≤ posteriorCoordinateEnergy Q t / (1 - |θ|) := by
  have hpos : 0 < 1 - |θ| := sub_pos.2 hθ
  unfold tiltedReportInformation posteriorCoordinateEnergy
  rw [Finset.sum_div]
  apply Finset.sum_le_sum
  intro y _
  have hy := tilt_multiplier_lower Q t θ y
  have hden := hpos.trans_le hy
  rw [tiltedOutputMass_eq]
  by_cases hp : uniformAverage Q y = 0
  · simp [hp]
  · rw [show (uniformAverage Q y * posteriorBias Q t y) ^ 2 /
        (uniformAverage Q y * (1 + θ * posteriorBias Q t y)) =
        uniformAverage Q y * posteriorBias Q t y ^ 2 /
          (1 + θ * posteriorBias Q t y) by field_simp [hp, hden.ne']]
    exact div_le_div_of_nonneg_left
      (mul_nonneg (uniformAverage_nonneg Q y) (sq_nonneg _)) hpos hy

theorem exists_tiltedReportInformation_le (Q : Channel T) {ε : ℝ} (hQ : PureLDP Q ε)
    (hT : 0 < T) :
    ∃ t, ∀ θ : ℝ, |θ| < 1 →
      tiltedReportInformation Q t θ ≤ posteriorVarianceBound ε / ((T : ℝ) * (1 - |θ|)) := by
  obtain ⟨t, ht⟩ := exists_posteriorCoordinateEnergy_le Q hQ hT
  refine ⟨t, fun θ hθ => (tiltedReportInformation_le Q t hθ).trans ?_⟩
  rw [div_mul_eq_div_div]
  exact div_le_div_of_nonneg_right ht (sub_nonneg.2 hθ.le)

end Paper
