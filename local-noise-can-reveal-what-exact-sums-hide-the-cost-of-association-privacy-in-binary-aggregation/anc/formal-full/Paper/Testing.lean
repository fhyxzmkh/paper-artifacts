import Paper.Intro
import Paper.ScalarRisk.Variance

set_option autoImplicit false

namespace Paper

section FiniteComparison

variable {α : Type*} [Fintype α]

/-- Bhattacharyya affinity of two finite laws with respect to counting measure. -/
noncomputable def affinity (p q : α → ℝ) : ℝ :=
  ∑ z, Real.sqrt (p z) * Real.sqrt (q z)

theorem affinity_nonneg (p q : α → ℝ) : 0 ≤ affinity p q :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)

theorem affinity_product {ι : Type*} [Fintype ι] [DecidableEq ι] {Ω : ι → Type*} [∀ i, Fintype (Ω i)]
    (p q : ∀ i, Ω i → ℝ) (hp : ∀ i z, 0 ≤ p i z) (hq : ∀ i z, 0 ≤ q i z) :
    affinity (fun z : ∀ i, Ω i => ∏ i, p i (z i)) (fun z : ∀ i, Ω i => ∏ i, q i (z i)) =
      ∏ i, affinity (p i) (q i) := by
  classical
  unfold affinity
  rw [Fintype.prod_sum]
  apply Finset.sum_congr rfl
  intro z _
  rw [Real.sqrt_prod _ (fun i _ => hp i (z i)),
    Real.sqrt_prod _ (fun i _ => hq i (z i)), ← Finset.prod_mul_distrib]

theorem TV_le_sqrt_one_sub_affinity_sq (p q : α → ℝ)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (hpm : ∑ z, p z = 1) (hqm : ∑ z, q z = 1) :
    TV p q ≤ Real.sqrt (1 - affinity p q ^ 2) := by
  let f := fun z => |Real.sqrt (p z) - Real.sqrt (q z)|
  let g := fun z => Real.sqrt (p z) + Real.sqrt (q z)
  have hprod (z : α) : f z * g z = |p z - q z| := by
    have hgn : 0 ≤ g z := by dsimp [g]; positivity
    rw [show f z = |Real.sqrt (p z) - Real.sqrt (q z)| from rfl,
      ← abs_of_nonneg hgn, ← abs_mul]
    congr 1
    dsimp [g]
    nlinarith [Real.sq_sqrt (hp z), Real.sq_sqrt (hq z)]
  have hf : ∑ z, f z ^ 2 = 2 - 2 * affinity p q := by
    calc
      _ = ∑ z, (p z + q z - 2 * (Real.sqrt (p z) * Real.sqrt (q z))) := by
        apply Finset.sum_congr rfl
        intro z _
        have h := sq_abs (Real.sqrt (p z) - Real.sqrt (q z))
        dsimp [f]
        nlinarith [Real.sq_sqrt (hp z), Real.sq_sqrt (hq z)]
      _ = _ := by
        simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum,
          affinity, hpm, hqm]
        ring
  have hg : ∑ z, g z ^ 2 = 2 + 2 * affinity p q := by
    calc
      _ = ∑ z, (p z + q z + 2 * (Real.sqrt (p z) * Real.sqrt (q z))) := by
        apply Finset.sum_congr rfl
        intro z _
        dsimp [g]
        nlinarith [Real.sq_sqrt (hp z), Real.sq_sqrt (hq z)]
      _ = _ := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum, affinity, hpm, hqm]
        ring
  have h := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ f g
  simp only [hprod, hf, hg] at h
  apply Real.le_sqrt_of_sq_le
  unfold TV
  nlinarith only [h]

/-- The mass common to two probability laws is one minus their TV distance. -/
theorem sum_min_eq_one_sub_TV (p q : α → ℝ)
    (hpm : ∑ z, p z = 1) (hqm : ∑ z, q z = 1) :
    ∑ z, min (p z) (q z) = 1 - TV p q := by
  have hterm (z : α) : min (p z) (q z) = (p z + q z - |p z - q z|) / 2 := by
    rcases le_total (p z) (q z) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  calc
    _ = (∑ z, (p z + q z - |p z - q z|)) / 2 := by
      rw [Finset.sum_div]
      simp only [hterm]
    _ = _ := by
      simp only [Finset.sum_sub_distrib, Finset.sum_add_distrib, hpm, hqm, TV]
      ring

/-- Equal-prior squared error for two parameter values is bounded by their overlap. -/
theorem twoPoint_squaredRisk_lower (p q d : α → ℝ) (a b : ℝ)
    (hp : ∀ z, 0 ≤ p z) (hq : ∀ z, 0 ≤ q z)
    (hpm : ∑ z, p z = 1) (hqm : ∑ z, q z = 1) :
    (a - b) ^ 2 / 4 * (1 - TV p q) ≤
      ((∑ z, p z * (d z - a) ^ 2) + ∑ z, q z * (d z - b) ^ 2) / 2 := by
  have hterm (z : α) : (a - b) ^ 2 / 2 * min (p z) (q z) ≤
      p z * (d z - a) ^ 2 + q z * (d z - b) ^ 2 := by
    have hmid : (a - b) ^ 2 / 2 ≤ (d z - a) ^ 2 + (d z - b) ^ 2 := by
      nlinarith [sq_nonneg (2 * d z - a - b)]
    calc
      _ ≤ ((d z - a) ^ 2 + (d z - b) ^ 2) * min (p z) (q z) :=
        mul_le_mul_of_nonneg_right hmid (le_min (hp z) (hq z))
      _ = min (p z) (q z) * (d z - a) ^ 2 + min (p z) (q z) * (d z - b) ^ 2 := by ring
      _ ≤ _ := add_le_add (mul_le_mul_of_nonneg_right (min_le_left _ _) (sq_nonneg _))
        (mul_le_mul_of_nonneg_right (min_le_right _ _) (sq_nonneg _))
  have hs := Finset.sum_le_sum (s := Finset.univ) fun z _ => hterm z
  rw [← Finset.mul_sum, sum_min_eq_one_sub_TV p q hpm hqm, Finset.sum_add_distrib] at hs
  linarith only [hs]

end FiniteComparison

section RootRisk

variable {α : Type*} [Fintype α]

noncomputable def finiteRMS (w f : α → ℝ) : ℝ :=
  Real.sqrt (∑ z, w z * f z ^ 2)

theorem finiteRMS_nonneg (w f : α → ℝ) : 0 ≤ finiteRMS w f := Real.sqrt_nonneg _

theorem finiteRMS_neg (w f : α → ℝ) : finiteRMS w (-f) = finiteRMS w f := by
  simp [finiteRMS, Pi.neg_apply]

theorem finiteRMS_add_le (w f g : α → ℝ) (hw : ∀ z, 0 ≤ w z) :
    finiteRMS w (f + g) ≤ finiteRMS w f + finiteRMS w g := by
  let F := fun z => Real.sqrt (w z) * f z
  let G := fun z => Real.sqrt (w z) * g z
  have hF (z : α) : F z ^ 2 = w z * f z ^ 2 := by
    simp [F, mul_pow, Real.sq_sqrt (hw z)]
  have hG (z : α) : G z ^ 2 = w z * g z ^ 2 := by
    simp [G, mul_pow, Real.sq_sqrt (hw z)]
  have hFG (z : α) : F z * G z = w z * (f z * g z) := by
    dsimp [F, G]
    rw [mul_mul_mul_comm, ← sq, Real.sq_sqrt (hw z)]
  have hcross := Real.sum_mul_le_sqrt_mul_sqrt Finset.univ F G
  simp only [hFG, hF, hG] at hcross
  change ∑ z, w z * (f z * g z) ≤ finiteRMS w f * finiteRMS w g at hcross
  have hexpand : ∑ z, w z * (f z + g z) ^ 2 =
      (∑ z, w z * f z ^ 2) + (∑ z, w z * g z ^ 2) +
        2 * ∑ z, w z * (f z * g z) := by
    calc
      _ = ∑ z, (w z * f z ^ 2 + w z * g z ^ 2 + 2 * (w z * (f z * g z))) := by
        apply Finset.sum_congr rfl
        intro z _
        ring
      _ = _ := by simp [Finset.sum_add_distrib, Finset.mul_sum]
  have hf := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
    fun z _ => mul_nonneg (hw z) (sq_nonneg (f z)))
  have hg := Real.sq_sqrt (Finset.sum_nonneg (s := Finset.univ)
    fun z _ => mul_nonneg (hw z) (sq_nonneg (g z)))
  change finiteRMS w f ^ 2 = _ at hf
  change finiteRMS w g ^ 2 = _ at hg
  calc
    finiteRMS w (f + g) ≤ Real.sqrt ((finiteRMS w f + finiteRMS w g) ^ 2) := by
      apply Real.sqrt_le_sqrt
      simp only [Pi.add_apply, hexpand]
      nlinarith only [hf, hg, hcross]
    _ = _ := Real.sqrt_sq (add_nonneg (finiteRMS_nonneg ..) (finiteRMS_nonneg ..))

/-- The empirical-target transfer holds for every estimator on the joint observation space. -/
theorem abs_finiteRMS_sub_le (w d empirical population : α → ℝ) (hw : ∀ z, 0 ≤ w z) :
    |finiteRMS w (d - empirical) - finiteRMS w (d - population)| ≤
      finiteRMS w (empirical - population) := by
  have h1 := finiteRMS_add_le w (d - empirical) (empirical - population) hw
  have h2 := finiteRMS_add_le w (d - population) (-(empirical - population)) hw
  rw [show (d - empirical) + (empirical - population) = d - population by abel] at h1
  rw [show (d - population) + -(empirical - population) = d - empirical by abel,
    finiteRMS_neg] at h2
  exact abs_le.2 ⟨by linarith, by linarith⟩

theorem proportion_squaredRisk_eq (w d target : α → ℝ) :
    (∑ z, w z * ((1 + d z) / 2 - (1 + target z) / 2) ^ 2) =
      (∑ z, w z * (d z - target z) ^ 2) / 4 := by
  rw [Finset.sum_div]
  apply Finset.sum_congr rfl
  intro z _
  ring

end RootRisk

section EmpiricalSigns

open ScalarRisk

variable {n : ℕ}

/-- The law of an independent sample of signs of mean θ. -/
noncomputable def signSampleMass (n : ℕ) (θ : ℝ) : Bits n → ℝ :=
  bitWeight θ (fun _ => true)

theorem signSampleMass_nonneg (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1)
    (u : Bits n) : 0 ≤ signSampleMass n θ u := by
  unfold signSampleMass bitWeight
  apply Finset.prod_nonneg
  intro i _
  unfold transition
  split <;> linarith [hθ.1, hθ.2]

@[simp] theorem signSampleMass_sum (n : ℕ) (θ : ℝ) : ∑ u, signSampleMass n θ u = 1 :=
  bitWeight_sum _ _

/-- The sample sign average equals twice the empirical positive fraction minus one. -/
noncomputable def empiricalSignMean (u : Bits n) : ℝ :=
  2 * ((bitCount u).val : ℝ) / (n : ℝ) - 1

theorem empiricalSignMean_meanSquared (hn : 0 < n) (θ : ℝ) :
    ∑ u, signSampleMass n θ u * (empiricalSignMean u - θ) ^ 2 =
      (1 - θ ^ 2) / (n : ℝ) := by
  have hnR : (n : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hn
  have hcount : (bitCount (fun _ : Fin n => true)).val = n := by simp [bitCount]
  have hvar := (count_centered_moments θ (fun _ : Fin n => true)).2
  rw [hcount] at hvar
  let a := (n : ℝ) * ((1 - θ) / 2) + θ * n
  have hpoint (u : Bits n) : (empiricalSignMean u - θ) ^ 2 =
      (4 / (n : ℝ) ^ 2) * (((bitCount u).val : ℝ) - a) ^ 2 := by
    dsimp [empiricalSignMean, a]
    field_simp
    ring
  simp only [hpoint, signSampleMass]
  simp_rw [mul_left_comm (bitWeight θ (fun _ => true) _)]
  rw [← Finset.mul_sum]
  change (4 / (n : ℝ) ^ 2) * (∑ u, bitWeight θ (fun _ => true) u *
    (((bitCount u).val : ℝ) - a) ^ 2) = _
  change ∑ u, bitWeight θ (fun _ => true) u * (((bitCount u).val : ℝ) - a) ^ 2 =
    (n : ℝ) * ((1 - θ ^ 2) / 4) at hvar
  rw [hvar]
  field_simp

theorem empiricalSignMean_RMS_le (hn : 0 < n) (θ : ℝ) :
    finiteRMS (signSampleMass n θ) (fun u => empiricalSignMean u - θ) ≤
      1 / Real.sqrt (n : ℝ) := by
  rw [finiteRMS, empiricalSignMean_meanSquared hn θ]
  calc
    _ ≤ Real.sqrt (1 / (n : ℝ)) := by
      exact Real.sqrt_le_sqrt (div_le_div_of_nonneg_right (by nlinarith [sq_nonneg θ])
        (Nat.cast_nonneg _))
    _ = _ := by rw [Real.sqrt_div (by norm_num), Real.sqrt_one]

theorem affinity_signSampleMass_opposite (n : ℕ) {θ : ℝ} (hθ : θ ∈ Set.Icc (-1 : ℝ) 1) :
    affinity (signSampleMass n θ) (signSampleMass n (-θ)) =
      Real.sqrt (1 - θ ^ 2) ^ n := by
  have hp (b : Bool) : 0 ≤ transition θ true b := by
    unfold transition
    split <;> linarith [hθ.1, hθ.2]
  have hq (b : Bool) : 0 ≤ transition (-θ) true b := by
    unfold transition
    split <;> linarith [hθ.1, hθ.2]
  have hplus : 0 ≤ 1 + θ := by linarith [hθ.1]
  have hminus : 0 ≤ 1 - θ := by linarith [hθ.2]
  have hpq : 0 ≤ 1 - θ ^ 2 := by nlinarith [mul_nonneg hplus hminus]
  have halpha : Real.sqrt ((1 + θ) / 2) * Real.sqrt ((1 - θ) / 2) =
      Real.sqrt (1 - θ ^ 2) / 2 := by
    rw [← Real.sqrt_mul (by linarith [hθ.1] : 0 ≤ (1 + θ) / 2),
      show (1 + θ) / 2 * ((1 - θ) / 2) = (1 - θ ^ 2) / 4 by ring,
      Real.sqrt_div hpq]
    norm_num
  have hrow : affinity (transition θ true) (transition (-θ) true) = Real.sqrt (1 - θ ^ 2) := by
    unfold affinity
    rw [Fintype.sum_bool]
    simp only [transition, eq_self, ite_true, Bool.true_eq_false, ite_false]
    rw [show 1 + -θ = 1 - θ by ring, show 1 - -θ = 1 + θ by ring]
    rw [mul_comm (Real.sqrt ((1 - θ) / 2)) (Real.sqrt ((1 + θ) / 2)), halpha]
    ring
  unfold signSampleMass bitWeight
  rw [affinity_product (fun _ : Fin n => transition θ true)
    (fun _ : Fin n => transition (-θ) true) (fun _ b => hp b) (fun _ b => hq b)]
  simp [hrow]

theorem empiricalSignMean_transfer {α : Type*} [Fintype α] (hn : 0 < n)
    (θ : ℝ) (w : Bits n × α → ℝ) (d : α → ℝ) (hw : ∀ z, 0 ≤ w z)
    (hraw : ∀ u, ∑ y, w (u, y) = signSampleMass n θ u) :
    |finiteRMS w (fun z => d z.2 - empiricalSignMean z.1) -
      finiteRMS w (fun z => d z.2 - θ)| ≤ 1 / Real.sqrt (n : ℝ) := by
  calc
    _ ≤ finiteRMS w (fun z => empiricalSignMean z.1 - θ) :=
      abs_finiteRMS_sub_le w (fun z => d z.2) (fun z => empiricalSignMean z.1)
        (fun _ => θ) hw
    _ = finiteRMS (signSampleMass n θ) (fun u => empiricalSignMean u - θ) := by
      unfold finiteRMS
      congr 1
      rw [Fintype.sum_prod_type]
      apply Finset.sum_congr rfl
      intro u _
      change (∑ y, w (u, y) * (empiricalSignMean u - θ) ^ 2) =
        signSampleMass n θ u * (empiricalSignMean u - θ) ^ 2
      rw [← Finset.sum_mul, hraw]
    _ ≤ _ := empiricalSignMean_RMS_le hn θ

end EmpiricalSigns

end Paper
