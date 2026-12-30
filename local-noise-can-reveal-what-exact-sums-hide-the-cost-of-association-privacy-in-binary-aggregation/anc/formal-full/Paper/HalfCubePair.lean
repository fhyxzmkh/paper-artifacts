import Paper.HalfCubeFourth

set_option autoImplicit false

namespace Paper

section CovarianceAlgebra

variable {α : Type*} [Fintype α]

private theorem covariance_symm (p f g : α → ℝ) : covariance p f g = covariance p g f := by
  change (∑ y, p y * (f y * g y)) - (∑ y, p y * f y) * (∑ y, p y * g y) =
    (∑ y, p y * (g y * f y)) - (∑ y, p y * g y) * (∑ y, p y * f y)
  rw [mul_comm (∑ y, p y * g y) (∑ y, p y * f y)]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem covariance_add_left (p f g h : α → ℝ) :
    covariance p (fun y => f y + g y) h = covariance p f h + covariance p g h := by
  change (∑ y, p y * ((f y + g y) * h y)) - (∑ y, p y * (f y + g y)) * (∑ y, p y * h y) =
    ((∑ y, p y * (f y * h y)) - (∑ y, p y * f y) * (∑ y, p y * h y)) +
    ((∑ y, p y * (g y * h y)) - (∑ y, p y * g y) * (∑ y, p y * h y))
  simp only [add_mul, mul_add, Finset.sum_add_distrib]
  ring

private theorem covariance_add_right (p f g h : α → ℝ) :
    covariance p f (fun y => g y + h y) = covariance p f g + covariance p f h := by
  rw [covariance_symm p f (fun y => g y + h y), covariance_add_left,
    covariance_symm p g f, covariance_symm p h f]

private theorem covariance_scale_left (p f g : α → ℝ) (a : ℝ) :
    covariance p (fun y => a * f y) g = a * covariance p f g := by
  change (∑ y, p y * ((a * f y) * g y)) - (∑ y, p y * (a * f y)) * (∑ y, p y * g y) =
    a * ((∑ y, p y * (f y * g y)) - (∑ y, p y * f y) * (∑ y, p y * g y))
  simp only [mul_assoc, mul_left_comm (p _) a, ← Finset.mul_sum]
  ring

private theorem covariance_scale_both (p f g : α → ℝ) (a b : ℝ) :
    covariance p (fun y => a * f y) (fun y => b * g y) = a * b * covariance p f g := by
  rw [covariance_scale_left, covariance_symm p f (fun y => b * g y),
    covariance_scale_left, covariance_symm p g f, mul_assoc]

private theorem covariance_projection (p f g : α → ℝ) (a b : ℝ) :
    covariance p (fun y => a * f y + b * g y) (fun y => a * f y + b * g y) =
      a ^ 2 * covariance p f f + b ^ 2 * covariance p g g +
        2 * a * b * covariance p f g := by
  simp only [covariance_add_left, covariance_add_right, covariance_scale_both]
  rw [covariance_symm p g f]
  ring

private theorem finite_pair_moment (p f g : α → ℝ) :
    ∑ x : α × α, (p x.1 * p x.2) * (f x.1 * g x.2) = (∑ y, p y * f y) * ∑ y, p y * g y := by
  rw [Fintype.sum_prod_type, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro x _
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  ring

private theorem pairDifference_second (p f : α → ℝ) (hp : ∑ y, p y = 1) :
    ∑ x : α × α, (p x.1 * p x.2) * ((f x.1 - f x.2) / Real.sqrt 2) ^ 2 = covariance p f f := by
  let F := fun y => f y ^ 2
  have hpt (x : α × α) :
      (p x.1 * p x.2) * ((f x.1 - f x.2) / Real.sqrt 2) ^ 2 =
        ((p x.1 * p x.2) * (F x.1 * 1) + (p x.1 * p x.2) * (1 * F x.2) -
          2 * ((p x.1 * p x.2) * (f x.1 * f x.2))) / 2 := by
    rw [div_pow, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    dsimp [F]
    ring
  have hF1 : (∑ x : α × α, (p x.1 * p x.2) * F x.1) = ∑ y, p y * F y := by
    simpa only [mul_one, hp] using finite_pair_moment p F (fun _ => 1)
  have hF2 : (∑ x : α × α, (p x.1 * p x.2) * F x.2) = ∑ y, p y * F y := by
    simpa only [one_mul, mul_one, hp] using finite_pair_moment p (fun _ => 1) F
  simp only [hpt, ← Finset.sum_div, Finset.sum_sub_distrib, Finset.sum_add_distrib,
    ← Finset.mul_sum, mul_one, one_mul, hF1, hF2, finite_pair_moment]
  change ((∑ y, p y * F y) + (∑ y, p y * F y) -
    2 * ((∑ y, p y * f y) * ∑ y, p y * f y)) / 2 =
    (∑ y, p y * (f y * f y)) - (∑ y, p y * f y) * ∑ y, p y * f y
  simp only [F, pow_two]
  ring

private theorem covariance_finsetSum_left {ι : Type*} (p g : α → ℝ) (s : Finset ι)
    (f : ι → α → ℝ) :
    covariance p (fun y => ∑ i ∈ s, f i y) g = ∑ i ∈ s, covariance p (f i) g := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.sum_empty]
    change (∑ y, p y * (0 * g y)) - (∑ y, p y * 0) * (∑ y, p y * g y) = 0
    simp
  | @insert i s hi ih =>
    simp only [Finset.sum_insert hi, covariance_add_left, ih]

private theorem covariance_finsetSum_right {ι : Type*} (p f : α → ℝ) (s : Finset ι)
    (g : ι → α → ℝ) :
    covariance p f (fun y => ∑ i ∈ s, g i y) = ∑ i ∈ s, covariance p f (g i) := by
  rw [covariance_symm, covariance_finsetSum_left]
  apply Finset.sum_congr rfl
  intro i _
  exact covariance_symm p (g i) f

end CovarianceAlgebra

section BlockPair

variable {T : ℕ}

private theorem normalizedBlockSignSum_scaled (V : Finset (Fin T)) :
    normalizedBlockSignSum V = fun y => (Real.sqrt (V.card : ℝ))⁻¹ * blockSignSum V y := by
  funext y
  simp only [normalizedBlockSignSum, div_eq_mul_inv, mul_comm]

theorem halfCubeMask_normalizedBlock_variance {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) (V : Finset (Fin T)) (hV : 0 < V.card) :
    covariance (halfCubeMask hε hT).weight (normalizedBlockSignSum V) (normalizedBlockSignSum V) =
      1 - (V.card : ℝ) * (halfCubeMask hε hT).gain t ^ 2 := by
  have hV' : (V.card : ℝ) ≠ 0 := by exact_mod_cast hV.ne'
  rw [normalizedBlockSignSum_scaled, covariance_scale_both, halfCubeMask_block_variance hε hT t,
    ← pow_two, inv_pow, Real.sq_sqrt (Nat.cast_nonneg V.card)]
  field_simp

theorem halfCubeMask_normalizedBlock_covariance {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    (t : Fin T) {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card) :
    covariance (halfCubeMask hε hT).weight (normalizedBlockSignSum V) (normalizedBlockSignSum W) =
      -(Real.sqrt (V.card : ℝ) * Real.sqrt (W.card : ℝ) * (halfCubeMask hε hT).gain t ^ 2) := by
  have hV' : 0 < Real.sqrt (V.card : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hV)
  have hW' : 0 < Real.sqrt (W.card : ℝ) := Real.sqrt_pos.2 (by exact_mod_cast hW)
  rw [normalizedBlockSignSum_scaled V, normalizedBlockSignSum_scaled W, covariance_scale_both,
    halfCubeMask_block_covariance_disjoint hε hT t hVW]
  field_simp
  simp only [Real.sq_sqrt (Nat.cast_nonneg V.card), Real.sq_sqrt (Nat.cast_nonneg W.card)]

noncomputable def halfCubePairWeight {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (x : Row T × Row T) : ℝ :=
  (halfCubeMask hε hT).weight x.1 * (halfCubeMask hε hT).weight x.2

theorem halfCubePairWeight_nonneg {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (x : Row T × Row T) :
    0 ≤ halfCubePairWeight hε hT x :=
  mul_nonneg ((halfCubeMask hε hT).nonneg _) ((halfCubeMask hε hT).nonneg _)

theorem halfCubePairWeight_sum {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) :
    ∑ x, halfCubePairWeight hε hT x = 1 := by
  unfold halfCubePairWeight
  rw [Fintype.sum_prod_type]
  simp only [← Finset.mul_sum, (halfCubeMask hε hT).mass, mul_one]

theorem halfCubePairWeight_swap {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (x : Row T × Row T) :
    halfCubePairWeight hε hT (Prod.swap x) = halfCubePairWeight hε hT x := by
  unfold halfCubePairWeight
  rw [mul_comm]
  rfl

noncomputable def normalizedBlockPairProjection (V W : Finset (Fin T)) (a b : ℝ)
    (x : Row T × Row T) : ℝ :=
  ((a * normalizedBlockSignSum V x.1 + b * normalizedBlockSignSum W x.1) -
   (a * normalizedBlockSignSum V x.2 + b * normalizedBlockSignSum W x.2)) / Real.sqrt 2

theorem normalizedBlockPairProjection_swap (V W : Finset (Fin T)) (a b : ℝ) (x : Row T × Row T) :
    normalizedBlockPairProjection V W a b (Prod.swap x) = -normalizedBlockPairProjection V W a b x := by
  simp only [normalizedBlockPairProjection, Prod.fst_swap, Prod.snd_swap]
  ring

theorem halfCubePair_projection_second {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T) (t : Fin T)
    {V W : Finset (Fin T)} (hVW : Disjoint V W) (hV : 0 < V.card) (hW : 0 < W.card)
    (a b : ℝ) :
    ∑ x, halfCubePairWeight hε hT x * normalizedBlockPairProjection V W a b x ^ 2 =
      a ^ 2 * (1 - (V.card : ℝ) * (halfCubeMask hε hT).gain t ^ 2) +
      b ^ 2 * (1 - (W.card : ℝ) * (halfCubeMask hε hT).gain t ^ 2) -
      2 * a * b * (Real.sqrt (V.card : ℝ) * Real.sqrt (W.card : ℝ) * (halfCubeMask hε hT).gain t ^ 2) := by
  let f := fun y => a * normalizedBlockSignSum V y + b * normalizedBlockSignSum W y
  change (∑ x : Row T × Row T, ((halfCubeMask hε hT).weight x.1 *
    (halfCubeMask hε hT).weight x.2) * ((f x.1 - f x.2) / Real.sqrt 2) ^ 2) = _
  rw [pairDifference_second _ f (halfCubeMask hε hT).mass]
  unfold f
  rw [covariance_projection, halfCubeMask_normalizedBlock_variance hε hT t V hV,
    halfCubeMask_normalizedBlock_variance hε hT t W hW,
    halfCubeMask_normalizedBlock_covariance hε hT t hVW hV hW]
  ring

private theorem fourth_add_le (x y : ℝ) : (x + y) ^ 4 ≤ 8 * (x ^ 4 + y ^ 4) := by
  have h := mul_nonneg (sq_nonneg (x - y))
    (show 0 ≤ 2 * (x ^ 2 + y ^ 2) + 5 * (x + y) ^ 2 by positivity)
  nlinarith only [h]

theorem halfCubePair_projection_fourth {ε : ℝ} (hε : 0 ≤ ε) (hT : Odd T)
    {V W : Finset (Fin T)} (hV : 0 < V.card) (hW : 0 < W.card) (a b : ℝ) :
    ∑ x, halfCubePairWeight hε hT x * normalizedBlockPairProjection V W a b x ^ 4 ≤
      3072 * Real.exp (1 / 2) * (a ^ 4 + b ^ 4) := by
  let p := (halfCubeMask hε hT).weight
  let f := fun y => a * normalizedBlockSignSum V y + b * normalizedBlockSignSum W y
  have hp : ∑ y, p y = 1 := (halfCubeMask hε hT).mass
  have hf : ∑ y, p y * f y ^ 4 ≤ 768 * Real.exp (1 / 2) * (a ^ 4 + b ^ 4) := by
    calc
      _ ≤ ∑ y, p y * (8 * (a ^ 4 * normalizedBlockSignSum V y ^ 4 +
        b ^ 4 * normalizedBlockSignSum W y ^ 4)) := by
          apply Finset.sum_le_sum
          intro y _
          apply mul_le_mul_of_nonneg_left _ ((halfCubeMask hε hT).nonneg y)
          simpa only [f, mul_pow] using fourth_add_le
            (a * normalizedBlockSignSum V y) (b * normalizedBlockSignSum W y)
      _ = 8 * (a ^ 4 * (∑ y, p y * normalizedBlockSignSum V y ^ 4) +
        b ^ 4 * ∑ y, p y * normalizedBlockSignSum W y ^ 4) := by
          simp only [mul_left_comm (p _), ← Finset.mul_sum, Finset.sum_add_distrib, mul_add]
      _ ≤ _ := by
        have ha := mul_le_mul_of_nonneg_left (halfCubeMask_normalizedBlock_fourth hε hT V hV)
          (show 0 ≤ a ^ 4 by positivity)
        have hb := mul_le_mul_of_nonneg_left (halfCubeMask_normalizedBlock_fourth hε hT W hW)
          (show 0 ≤ b ^ 4 by positivity)
        change a ^ 4 * (∑ y, p y * normalizedBlockSignSum V y ^ 4) ≤ _ at ha
        change b ^ 4 * (∑ y, p y * normalizedBlockSignSum W y ^ 4) ≤ _ at hb
        linarith only [ha, hb]
  have hf1 : (∑ x : Row T × Row T, (p x.1 * p x.2) * f x.1 ^ 4) = ∑ y, p y * f y ^ 4 := by
    simpa only [mul_one, hp] using finite_pair_moment p (fun y => f y ^ 4) (fun _ => 1)
  have hf2 : (∑ x : Row T × Row T, (p x.1 * p x.2) * f x.2 ^ 4) = ∑ y, p y * f y ^ 4 := by
    simpa only [one_mul, mul_one, hp] using finite_pair_moment p (fun _ => 1) (fun y => f y ^ 4)
  change (∑ x : Row T × Row T, (p x.1 * p x.2) * ((f x.1 - f x.2) / Real.sqrt 2) ^ 4) ≤ _
  calc
    _ ≤ ∑ x : Row T × Row T, 2 * ((p x.1 * p x.2) * f x.1 ^ 4 +
        (p x.1 * p x.2) * f x.2 ^ 4) := by
          apply Finset.sum_le_sum
          intro x _
          rw [← mul_add, mul_left_comm (2 : ℝ)]
          apply mul_le_mul_of_nonneg_left _ (halfCubePairWeight_nonneg hε hT x)
          have hs : (Real.sqrt 2) ^ 4 = 4 := by
            rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
            norm_num
          rw [div_pow, hs]
          have hF := fourth_add_le (f x.1) (-f x.2)
          have hneg : (-f x.2) ^ 4 = f x.2 ^ 4 := by ring
          rw [← sub_eq_add_neg, hneg] at hF
          linarith only [hF]
    _ = 4 * ∑ y, p y * f y ^ 4 := by
      rw [← Finset.mul_sum, Finset.sum_add_distrib, hf1, hf2]
      ring
    _ ≤ _ := by linarith only [hf]

theorem covariance_blockSignSums (q : MaskLaw T) (V W : Finset (Fin T)) :
    covariance q.weight (blockSignSum V) (blockSignSum W) =
      ∑ i ∈ V, ∑ j ∈ W,
        covariance q.weight (fun y => sign (y i)) (fun y => sign (y j)) := by
  unfold blockSignSum
  rw [covariance_finsetSum_left]
  apply Finset.sum_congr rfl
  intro i _
  exact covariance_finsetSum_right q.weight (fun y => sign (y i)) W (fun j y => sign (y j))

theorem blockCovariance_eq_zero_of_pairwise_moments (q : MaskLaw T) {V W : Finset (Fin T)}
    (hVW : Disjoint V W)
    (hPair : ∀ i j, i ≠ j →
      (∑ y, q.weight y * (sign (y i) * sign (y j))) = q.gain i * q.gain j) :
    covariance q.weight (blockSignSum V) (blockSignSum W) = 0 := by
  rw [covariance_blockSignSums]
  apply Finset.sum_eq_zero
  intro i hi
  apply Finset.sum_eq_zero
  intro j hj
  have hne : i ≠ j := fun he => (Finset.disjoint_left.1 hVW hi) (by simpa [he] using hj)
  change (∑ y, q.weight y * (sign (y i) * sign (y j))) - q.gain i * q.gain j = 0
  rw [hPair i j hne, sub_self]

end BlockPair

end Paper
