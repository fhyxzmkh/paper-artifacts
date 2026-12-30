import Paper.SmoothingApplication
import Paper.MomentProduct

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T m : ℕ}

/-- With all raw bits positive, the scalar experiment is an ordinary binomial count. -/
theorem countMass_all_true_eq_binomial (β : ℝ) (k : Fin (m + 1)) :
    ScalarRisk.countMass (2*β-1) (fun _ : Fin m => true) k =
      ScalarRisk.binomialCountMass m β k.val := by
  let r := Fin.last m
  have hrep : ScalarRisk.representative r = fun _ => true := by
    funext i
    simp [ScalarRisk.representative, r, i.isLt]
  have hp : (1 + (2*β-1)) / 2 = β := by ring
  have hq : (1 - (2*β-1)) / 2 = 1-β := by ring
  rw [← hrep, ← ScalarRisk.scalarMass, ScalarRisk.scalarMass_eq_binomial_convolution, hp, hq]
  simp only [r, Fin.val_last, Nat.sub_self]
  rw [Finset.sum_eq_single (k.val, 0)]
  · simp [ScalarRisk.binomialCountMass]
  · intro ij hij hne
    have hj : 0 < ij.2 := by
      have he := Finset.mem_antidiagonal.mp hij
      by_contra! hd
      have hz : ij.2 = 0 := by omega
      exact hne (Prod.ext (by simp at he ⊢; omega) hz)
    simp [ScalarRisk.binomialCountMass, Nat.choose_eq_zero_of_lt hj]
  · simp

/-- Independent user latents with a common marginal chance of a true flag give
the exact binomial count distribution. No independence between different columns is used. -/
theorem independentFlags_countMass {Ω : Fin m → Type*} [∀ i, Fintype (Ω i)]
    (w : ∀ i, Ω i → ℝ) (hmass : ∀ i, ∑ u, w i u = 1)
    (flag : ∀ i, Ω i → Bool) (β : ℝ)
    (htrue : ∀ i, ∑ u, (if flag i u = true then w i u else 0) = β)
    (k : Fin (m + 1)) :
    ∑ u : (∀ i, Ω i), (if ScalarRisk.bitCount (fun i => flag i (u i)) = k
      then ∏ i, w i (u i) else 0) = ScalarRisk.binomialCountMass m β k.val := by
  classical
  let F (u : ∀ i, Ω i) : ScalarRisk.Bits m := fun i => flag i (u i)
  let W (u : ∀ i, Ω i) : ℝ := ∏ i, w i (u i)
  have hbit (i : Fin m) (b : Bool) :
      (∑ u, if flag i u = b then w i u else 0) =
        ScalarRisk.transition (2*β-1) true b := by
    have hadd :
        (∑ u, if flag i u = true then w i u else 0) +
          (∑ u, if flag i u = false then w i u else 0) = 1 := by
      rw [← Finset.sum_add_distrib, ← hmass i]
      apply Finset.sum_congr rfl
      intro u _
      cases flag i u <;> simp
    cases b <;> simp [ScalarRisk.transition] <;> linarith [htrue i]
  have hpush (y : ScalarRisk.Bits m) :
      (∑ u, if F u = y then W u else 0) =
        ScalarRisk.bitWeight (2*β-1) (fun _ => true) y := by
    calc
      _ = ∑ u : (∀ i, Ω i), ∏ i, if flag i (u i) = y i then w i (u i) else 0 := by
        apply Finset.sum_congr rfl
        intro u _
        by_cases hu : F u = y
        · rw [ite_eq_left hu]
          apply Finset.prod_congr rfl
          intro i _
          exact (ite_eq_left (congrFun hu i)).symm
        · rw [ite_eq_right hu]
          obtain ⟨i, hi⟩ := Function.ne_iff.mp hu
          exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm
      _ = _ := by
        rw [← Fintype.prod_sum (fun i u => if flag i u = y i then w i u else 0)]
        simp only [hbit, ScalarRisk.bitWeight]
  rw [← countMass_all_true_eq_binomial]
  unfold ScalarRisk.countMass
  change (∑ u, if ScalarRisk.bitCount (F u) = k then W u else 0) = _
  calc
    _ = ∑ u : (∀ i, Ω i), ∑ y : ScalarRisk.Bits m,
        if F u = y then (if ScalarRisk.bitCount y = k then W u else 0) else 0 := by
      simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro y _
      by_cases hy : ScalarRisk.bitCount y = k
      · simpa only [hy, ite_true] using hpush y
      · simp [hy]

noncomputable def latentWalshEnergy (q p : MaskLaw T) (c : Fin T → Fin (m + 1)) : ℝ :=
  ∑ I ∈ (Finset.univ : Finset (Finset (Fin T))).erase ∅,
    (walshGap q p I)^2 * ∏ t ∈ I, (1 + ((c t).val : ℝ))⁻¹

theorem latentWalshEnergy_nonneg (q p : MaskLaw T) (c : Fin T → Fin (m + 1)) :
    0 ≤ latentWalshEnergy q p c :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (Finset.prod_nonneg fun _ _ => by positivity)

theorem latentWalshEnergy_mean_le {Ω : Type*} [Fintype Ω] (q p : MaskLaw T) (β : ℝ)
    (w : Ω → ℝ) (hw : ∀ u, 0 ≤ w u) (c : Ω → Fin T → Fin (m + 1))
    (hbin : ∀ (t : Fin T) (k : Fin (m + 1)),
      ∑ u, (if c u t = k then w u else 0) = ScalarRisk.binomialCountMass m β k.val) :
    ∑ u, w u * latentWalshEnergy q p (c u) ≤ smoothingEnergy (m + 1) β q p := by
  classical
  let S := (Finset.univ : Finset (Finset (Fin T))).erase ∅
  unfold latentWalshEnergy
  simp only [Finset.mul_sum]
  rw [Finset.sum_comm]
  change (∑ I ∈ S, ∑ u, w u * ((walshGap q p I)^2 *
    ∏ t ∈ I, (1 + ((c u t).val : ℝ))⁻¹)) ≤ _
  calc
    _ = ∑ I ∈ S, (walshGap q p I)^2 *
        (∑ u, w u * ∏ t ∈ I, (1 + ((c u t).val : ℝ))⁻¹) := by
      apply Finset.sum_congr rfl
      intro I _
      rw [Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro u _
      ring
    _ ≤ _ := by
      unfold smoothingEnergy
      simp only [Nat.add_sub_cancel]
      apply Finset.sum_le_sum
      intro I hI
      apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
      exact ScalarRisk.expected_inverse_count_prod_le β I
        (Finset.ne_empty_iff_nonempty.mp (Finset.mem_erase.mp hI).1) w hw c
        (fun t _ k => hbin t k)

/-- Averaging the conditional TV estimates keeps the exact negative binomial moments,
even when fair counts are dependent across coordinates. -/
theorem TV_latent_binomial_smoothing {Ω Z : Type*} [Fintype Ω] [Fintype Z]
    (q p : MaskLaw T) (β : ℝ) (w : Ω → ℝ)
    (hw : ∀ u, 0 ≤ w u) (hws : ∑ u, w u = 1)
    (c : Ω → Fin T → Fin (m + 1)) (A B : Ω → Z → ℝ)
    (hbin : ∀ (t : Fin T) (k : Fin (m + 1)),
      ∑ u, (if c u t = k then w u else 0) = ScalarRisk.binomialCountMass m β k.val)
    (hloc : ∀ u, TV (A u) (B u) ≤ Real.sqrt (latentWalshEnergy q p (c u)) / 2) :
    TV (fun z => ∑ u, w u * A u z) (fun z => ∑ u, w u * B u z) ≤
      Real.sqrt (smoothingEnergy (m + 1) β q p) / 2 := by
  let E (u : Ω) := latentWalshEnergy q p (c u)
  have hE (u : Ω) : 0 ≤ E u := latentWalshEnergy_nonneg q p (c u)
  have hmean : 0 ≤ ∑ u, w u * E u := Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (hE u)
  have hroot : ∑ u, w u * Real.sqrt (E u) ≤ Real.sqrt (∑ u, w u * E u) := by
    apply (sq_le_sq₀ (Finset.sum_nonneg fun u _ => mul_nonneg (hw u) (Real.sqrt_nonneg _))
      (Real.sqrt_nonneg _)).mp
    rw [Real.sq_sqrt hmean]
    have hcs := Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
      (s := (Finset.univ : Finset Ω)) (f := w) (g := fun u => w u * E u)
      (r := fun u => w u * Real.sqrt (E u))
      (fun u _ => hw u) (fun u _ => mul_nonneg (hw u) (hE u))
      (fun u _ => by rw [mul_pow, Real.sq_sqrt (hE u)]; exact le_of_eq (by ring))
    simpa only [hws, one_mul] using hcs
  calc
    _ ≤ ∑ u, w u * TV (A u) (B u) := TV_mixture_le w hw A B
    _ ≤ ∑ u, w u * (Real.sqrt (E u) / 2) :=
      Finset.sum_le_sum fun u _ => mul_le_mul_of_nonneg_left (hloc u) (hw u)
    _ = (∑ u, w u * Real.sqrt (E u)) / 2 := by simp only [← mul_div_assoc, ← Finset.sum_div]
    _ ≤ _ := div_le_div_of_nonneg_right
      (hroot.trans (Real.sqrt_le_sqrt (latentWalshEnergy_mean_le q p β w hw c hbin))) (by norm_num)

end Paper
