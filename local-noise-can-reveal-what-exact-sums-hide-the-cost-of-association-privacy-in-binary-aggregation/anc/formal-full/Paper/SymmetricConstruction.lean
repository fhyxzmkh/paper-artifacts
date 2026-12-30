import Paper.UniformConstruction
import Paper.LayerLaw
import Paper.FeedbackProduct
import Paper.ColumnPermutation
import Paper.ScalarRisk.Count
import Mathlib.Algebra.Group.Units.Equiv

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T h : ℕ}

def reindexMaskRow (e : Equiv.Perm (Fin T)) : Equiv.Perm (Row T) where
  toFun y := y ∘ e
  invFun y := y ∘ e.symm
  left_inv y := by funext t; simp
  right_inv y := by funext t; simp

def MaskLaw.PermutationInvariant (q : MaskLaw T) : Prop :=
  ∀ (e : Equiv.Perm (Fin T)) y, q.weight (reindexMaskRow e y) = q.weight y

private theorem permutation_card_pos (T : ℕ) : 0 < (Fintype.card (Equiv.Perm (Fin T)) : ℝ) := by
  exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Equiv.Perm (Fin T)))

noncomputable def MaskLaw.permutationAverage (q : MaskLaw T) : MaskLaw T where
  weight y := (∑ e : Equiv.Perm (Fin T), q.weight (reindexMaskRow e y)) /
    (Fintype.card (Equiv.Perm (Fin T)) : ℝ)
  nonneg y := div_nonneg (Finset.sum_nonneg fun e _ => q.nonneg (reindexMaskRow e y))
    (permutation_card_pos T).le
  mass := by
    rw [← Finset.sum_div, Finset.sum_comm]
    have he (e : Equiv.Perm (Fin T)) : ∑ y, q.weight (reindexMaskRow e y) = 1 :=
      (Fintype.sum_equiv (reindexMaskRow e) _ _ (fun _ => rfl)).trans q.mass
    simp [he]

theorem MaskLaw.permutationAverage_invariant (q : MaskLaw T) :
    q.permutationAverage.PermutationInvariant := by
  intro e y
  change (∑ p : Equiv.Perm (Fin T), q.weight (reindexMaskRow p (reindexMaskRow e y))) /
      (Fintype.card (Equiv.Perm (Fin T)) : ℝ) =
    (∑ p : Equiv.Perm (Fin T), q.weight (reindexMaskRow p y)) /
      (Fintype.card (Equiv.Perm (Fin T)) : ℝ)
  exact congrArg (· / (Fintype.card (Equiv.Perm (Fin T)) : ℝ)) <|
    Fintype.sum_equiv (Equiv.mulLeft e) _ _ (fun _ => rfl)

theorem MaskLaw.permutationAverage_pureLDP (q : MaskLaw T) {ε : ℝ} (hq : PureLDP q.channel ε) :
    PureLDP q.permutationAverage.channel ε := by
  apply (q.permutationAverage.channel_pureLDP_iff ε).2
  intro y z
  have hq' := (q.channel_pureLDP_iff ε).1 hq
  change (∑ p : Equiv.Perm (Fin T), q.weight (reindexMaskRow p y)) /
      (Fintype.card (Equiv.Perm (Fin T)) : ℝ) ≤
    Real.exp ε * ((∑ p : Equiv.Perm (Fin T), q.weight (reindexMaskRow p z)) /
      (Fintype.card (Equiv.Perm (Fin T)) : ℝ))
  rw [← mul_div_assoc, Finset.mul_sum]
  exact div_le_div_of_nonneg_right
    (Finset.sum_le_sum fun p _ => hq' (reindexMaskRow p y) (reindexMaskRow p z))
    (permutation_card_pos T).le

theorem MaskLaw.permutationAverage_density (q : MaskLaw T) (y : Row T) :
    q.permutationAverage.density y =
      (∑ e : Equiv.Perm (Fin T), q.density (reindexMaskRow e y)) /
        (Fintype.card (Equiv.Perm (Fin T)) : ℝ) := by
  simp only [MaskLaw.density, MaskLaw.permutationAverage, ← mul_div_assoc, Finset.mul_sum]

theorem MaskLaw.permutationAverage_density_bounds (q : MaskLaw T) {a b : ℝ}
    (hq : ∀ y, a ≤ q.density y ∧ q.density y ≤ b) (y : Row T) :
    a ≤ q.permutationAverage.density y ∧ q.permutationAverage.density y ≤ b := by
  rw [q.permutationAverage_density]
  constructor
  · apply (le_div_iff₀ (permutation_card_pos T)).2
    calc
      _ = ∑ _ : Equiv.Perm (Fin T), a := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun e _ => (hq (reindexMaskRow e y)).1
  · apply (div_le_iff₀ (permutation_card_pos T)).2
    calc
      _ ≤ ∑ _ : Equiv.Perm (Fin T), b := Finset.sum_le_sum fun e _ => (hq (reindexMaskRow e y)).2
      _ = _ := by simp [mul_comm]

private theorem reindex_moment_sum (q : MaskLaw T) (e : Equiv.Perm (Fin T)) (I : Finset (Fin T)) :
    ∑ y, q.weight (reindexMaskRow e y) * walshChar I y = q.moment (I.map e.symm.toEmbedding) := by
  unfold MaskLaw.moment
  apply Fintype.sum_equiv (reindexMaskRow e)
  intro y
  congr 1
  simp [walshChar, Finset.prod_map, reindexMaskRow]

theorem MaskLaw.permutationAverage_moments (q : MaskLaw T) (m : ℕ → ℝ)
    (hq : ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = m I.card)
    (I : Finset (Fin T)) (hI : I.card ≤ h) :
    q.permutationAverage.moment I = m I.card := by
  have hc : (Fintype.card (Equiv.Perm (Fin T)) : ℝ) ≠ 0 := (permutation_card_pos T).ne'
  unfold MaskLaw.moment MaskLaw.permutationAverage
  simp only [div_mul_eq_mul_div, ← Finset.sum_div, Finset.sum_mul]
  rw [Finset.sum_comm]
  have h (e : Equiv.Perm (Fin T)) : q.moment (I.map e.symm.toEmbedding) = m I.card := by
    simpa only [Finset.card_map] using hq (I.map e.symm.toEmbedding) (by simpa using hI)
  simp only [reindex_moment_sum, h, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    mul_div_cancel_left₀ _ hc]

theorem MaskLaw.moment_eq_of_card_eq {q : MaskLaw T} (hq : q.PermutationInvariant)
    {I J : Finset (Fin T)} (hIJ : I.card = J.card) : q.moment I = q.moment J := by
  classical
  let f : Fin T → Bool := fun t => decide (t ∈ J)
  let g : Fin T → Bool := fun t => decide (t ∈ I)
  have hcard : (Finset.univ.filter fun t => f t = true).card =
      (Finset.univ.filter fun t => g t = true).card := by simpa [f, g] using hIJ.symm
  obtain ⟨e, he⟩ := exists_perm_of_count_true_eq f g hcard
  have hh (t : Fin T) : e t ∈ I ↔ t ∈ J := by
    simpa only [g, f, decide_eq_decide] using he t
  have hmap : I.map e.symm.toEmbedding = J := by
    ext t
    constructor
    · intro ht
      obtain ⟨i, hi, hei⟩ := Finset.mem_map.mp ht
      have hite : e.symm i = t := hei
      rw [← hite]
      exact (hh (e.symm i)).1 (by simpa using hi)
    · intro ht
      exact Finset.mem_map.mpr ⟨e t, (hh t).2 ht, e.symm_apply_apply t⟩
  rw [← hmap, ← reindex_moment_sum q e I]
  simp only [hq e, MaskLaw.moment]

private theorem layerRepresentative_index (k : Fin (T + 1)) :
    layerIndex (fun t => !(ScalarRisk.representative k t)) = k := by
  apply Fin.ext
  change (Finset.univ.filter fun t : Fin T => (!ScalarRisk.representative k t) = false).card = k.val
  have hh (t : Fin T) : (!ScalarRisk.representative k t) = false ↔
      ScalarRisk.representative k t = true := by cases ScalarRisk.representative k t <;> decide
  simp only [hh]
  exact congrArg Fin.val (ScalarRisk.bitCount_representative k)

theorem MaskLaw.weight_eq_of_layerIndex_eq {q : MaskLaw T} (hq : q.PermutationInvariant)
    {y z : Row T} (h : layerIndex y = layerIndex z) : q.weight y = q.weight z := by
  have hn (b : Bool) : (!b) = true ↔ b = false := by cases b <;> decide
  have hcount : (Finset.univ.filter fun t : Fin T => (!y t) = true).card =
      (Finset.univ.filter fun t : Fin T => (!z t) = true).card := by
    simpa only [hn, layerIndex, negativeCoordinates] using congrArg Fin.val h
  obtain ⟨e, he⟩ := exists_perm_of_count_true_eq (fun t => !y t) (fun t => !z t) hcount
  have hw : reindexMaskRow e z = y := by
    funext t
    have hh := he t
    simpa [reindexMaskRow] using hh
  exact hw ▸ hq e z

theorem MaskLaw.exists_layerDensity {q : MaskLaw T} (hq : q.PermutationInvariant) :
    ∃ f : Fin (T + 1) → ℝ, (∀ k, 0 ≤ f k) ∧
      (∑ k, (T.choose k.val : ℝ) * f k = (2 : ℝ)^T) ∧
      ∀ y, q.density y = f (layerIndex y) := by
  let f : Fin (T + 1) → ℝ := fun k => q.density (fun t => !(ScalarRisk.representative k t))
  have hf (y : Row T) : q.density y = f (layerIndex y) := by
    unfold f MaskLaw.density
    congr 1
    exact q.weight_eq_of_layerIndex_eq hq (layerRepresentative_index _).symm
  refine ⟨f, fun k => mul_nonneg (Nat.cast_nonneg _) (q.nonneg _), ?_, hf⟩
  rw [← sum_by_layers]
  simp only [← hf, MaskLaw.density, ← Finset.mul_sum, q.mass, mul_one, cube_card,
    Nat.cast_pow, Nat.cast_ofNat]

theorem full_moments_eq_productMask {q : MaskLaw T} {μ : ℝ} (hμ : 0 ≤ μ ∧ μ ≤ 1)
    (hm : ∀ I : Finset (Fin T), q.moment I = μ^I.card) :
    q.weight = (productMask (fun _ => μ) (fun _ => hμ)).weight := by
  let p : MaskLaw T := productMask (fun _ => μ) (fun _ => hμ)
  have hcoeff (I : Finset (Fin T)) : walshCoeff q.density I = walshCoeff p.density I := by
    rw [q.walshCoeff_density, p.walshCoeff_density, hm]
    unfold p
    rw [productMask_moment, Finset.prod_const]
  funext y
  have hd : q.density y = p.density y := by
    rw [← walsh_inversion q.density y]
    simp only [hcoeff, walsh_inversion]
  unfold MaskLaw.density at hd
  exact mul_left_cancel₀ (show (Fintype.card (Row T) : ℝ) ≠ 0 by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)) hd

@[simp] theorem layerIndex_reindexMaskRow (e : Equiv.Perm (Fin T)) (y : Row T) :
    layerIndex (reindexMaskRow e y) = layerIndex y := by
  apply Fin.ext
  have p : {t : Fin T // reindexMaskRow e y t = false} ≃ {t : Fin T // y t = false} :=
    e.subtypeEquiv (fun _ => Iff.rfl)
  simpa only [Fintype.card_subtype, layerIndex, negativeCoordinates] using Fintype.card_congr p

theorem layerMask_permutationInvariant (f : Fin (T + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hm : ∑ k, (T.choose k.val : ℝ) * f k = (2 : ℝ)^T) :
    (layerMask f hf hm).PermutationInvariant := by
  intro e y
  change f (layerIndex (reindexMaskRow e y)) / (2 : ℝ)^T = f (layerIndex y) / (2 : ℝ)^T
  rw [layerIndex_reindexMaskRow]

/-- The existence proof can use just T+1 layer densities, with the same budget and moment matching. -/
theorem exists_layer_uniform_mask (hT : 0 < T) (hh : 0 < h) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ (f : Fin (T + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
      (hm : ∑ k, (T.choose k.val : ℝ) * f k = (2 : ℝ)^T),
      (∀ k, 1 - α ≤ f k ∧ f k ≤ 1 + α) ∧
        ∀ I : Finset (Fin T), I.card ≤ h →
          (layerMask f hf hm).moment I = (extensionGain T h α)^I.card := by
  obtain ⟨q, hqbounds, hqmoments⟩ := exists_uniform_moment_mask hT hh hα₀ hα₁
  let p := q.permutationAverage
  obtain ⟨f, hf, hfm, hd⟩ := p.exists_layerDensity q.permutationAverage_invariant
  refine ⟨f, hf, hfm, ?_, ?_⟩
  · intro k
    let y : Row T := fun t => !(ScalarRisk.representative k t)
    have hy : layerIndex y = k := layerRepresentative_index k
    rw [← hy, ← hd y]
    exact q.permutationAverage_density_bounds hqbounds y
  · intro I hI
    have hC : (Fintype.card (Row T) : ℝ) ≠ 0 := by
      exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
    have hweight (y : Row T) : (layerMask f hf hfm).weight y = p.weight y := by
      apply mul_left_cancel₀ hC
      change (layerMask f hf hfm).density y = p.density y
      rw [layerMask_density, hd y]
    calc
      _ = p.moment I := by simp only [MaskLaw.moment, hweight]
      _ = _ := q.permutationAverage_moments (fun j => (extensionGain T h α)^j) hqmoments I hI

private theorem mask_eq_of_weight_eq (q p : MaskLaw T) (h : q.weight = p.weight) : q = p := by
  cases q
  cases p
  cases h
  rfl

theorem uniform_full_order_product (n : ℕ) (hT : 0 < T) {ε : ℝ} (hε : 0 < ε) :
    let μ := extensionGain T T (extensionBudgetFraction ε)
    ∃ hμ : ∀ _ : Fin T, 0 ≤ μ ∧ μ ≤ 1,
      PureLDP (productMask (fun _ => μ) hμ).channel ε ∧
        Calibrated (productMask (fun _ => μ) hμ).channel (fun _ => μ) ∧
        Dfb (productMask (fun _ => μ) hμ) n = 0 := by
  let μ := extensionGain T T (extensionBudgetFraction ε)
  obtain ⟨hα₀, hα₁⟩ := extensionBudgetFraction_bounds hε
  obtain ⟨_, _, hμ₀, hμ₁, _⟩ := extension_gain_bounds hT hT hα₀ hα₁.le
  obtain ⟨q, hqε, hqcal, hm, _⟩ := exists_uniform_private_mask hT hT hε
  let hμ : 0 ≤ μ ∧ μ ≤ 1 := ⟨hμ₀.le, hμ₁.trans (by norm_num)⟩
  let p := productMask (fun _ : Fin T => μ) (fun _ => hμ)
  have hw : q.weight = p.weight := full_moments_eq_productMask hμ (fun I =>
    hm I (by simpa using Finset.card_le_univ I))
  have heq : q = p := mask_eq_of_weight_eq q p hw
  have hεp : PureLDP p.channel ε := by rw [← heq]; exact hqε
  have hcalp : Calibrated p.channel (fun _ => μ) := by rw [← heq]; exact hqcal
  exact ⟨fun _ => hμ, hεp, hcalp, productMask_Dfb_eq_zero _ _ (fun _ => hμ₁.trans_lt (by norm_num))⟩

end Paper
