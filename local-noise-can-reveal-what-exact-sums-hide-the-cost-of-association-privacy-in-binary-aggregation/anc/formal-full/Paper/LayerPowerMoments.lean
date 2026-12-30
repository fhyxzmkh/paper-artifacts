import Paper.LayerDegree
import Paper.LayerFeasibility
import Paper.FairMixture

set_option autoImplicit false

open Polynomial

namespace Paper

variable {T h : ℕ} {μ : ℝ}

noncomputable def productLayerDensity (T : ℕ) (μ : ℝ) (i : Fin (T + 1)) : ℝ :=
  (1 - μ)^i.val * (1 + μ)^(T - i.val)

theorem productLayerDensity_nonneg (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (i : Fin (T + 1)) :
    0 ≤ productLayerDensity T μ i := by
  unfold productLayerDensity
  exact mul_nonneg (pow_nonneg (sub_nonneg.mpr hμ.2) _) (pow_nonneg (by linarith [hμ.1]) _)

theorem productLayerDensity_normalized (T : ℕ) (μ : ℝ) :
    ∑ i : Fin (T + 1), (T.choose i.val : ℝ) * productLayerDensity T μ i = (2 : ℝ)^T := by
  unfold productLayerDensity
  rw [Fin.sum_univ_eq_sum_range (fun i => (T.choose i : ℝ) * ((1 - μ)^i * (1 + μ)^(T - i)))]
  have h := add_pow (1 - μ) (1 + μ) T
  rw [show 1 - μ + (1 + μ) = (2 : ℝ) by ring] at h
  rw [h]
  apply Finset.sum_congr rfl
  intro i _
  ring

theorem productMask_density_layer (μ : ℝ) (hμ : ∀ _ : Fin T, 0 ≤ μ ∧ μ ≤ 1) (u : Row T) :
    (productMask (fun _ => μ) hμ).density u = productLayerDensity T μ (layerIndex u) := by
  let neg := negativeCoordinates u
  let k := (layerIndex u).val
  have hk : k ≤ T := Nat.le_of_lt_succ (layerIndex u).isLt
  have hbit (t : Fin T) : (if u t = true then truthProb μ else 1 - truthProb μ) =
      if t ∈ neg then (1 - μ) / 2 else (1 + μ) / 2 := by
    cases hu : u t <;> simp [neg, negativeCoordinates, hu, truthProb]
    ring
  have hA : (Finset.univ.filter (fun t => t ∈ neg)) = neg := by simp
  have hB : (Finset.univ.filter (fun t => ¬ t ∈ neg)) = negᶜ := by ext t; simp
  rw [MaskLaw.density, cube_card, Nat.cast_pow, Nat.cast_ofNat]
  change (2 : ℝ)^T * (∏ t, if u t = true then truthProb μ else 1 - truthProb μ) =
    (1 - μ)^k * (1 + μ)^(T - k)
  simp_rw [hbit]
  rw [Finset.prod_ite, hA, hB, Finset.prod_const, Finset.prod_const, Finset.card_compl,
    Fintype.card_fin, show neg.card = k from rfl, div_pow, div_pow, div_mul_div_comm,
    ← pow_add, Nat.add_sub_of_le hk]
  field_simp

theorem weightedLayer_polynomial_eq_of_power_moments (f g : Fin (T+1) → ℝ)
    (hpower : ∀ j : ℕ, j ≤ h →
      (∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i * (i.val : ℝ)^j) =
      ∑ i : Fin (T+1), (T.choose i.val : ℝ) * g i * (i.val : ℝ)^j)
    (p : ℝ[X]) (hp : p.natDegree ≤ h) :
    (∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i * p.eval (i.val : ℝ)) =
      ∑ i : Fin (T+1), (T.choose i.val : ℝ) * g i * p.eval (i.val : ℝ) := by
  have hsum (w : Fin (T+1) → ℝ) :
      (∑ i : Fin (T+1), (T.choose i.val : ℝ) * w i * p.eval (i.val : ℝ)) =
        ∑ j ∈ Finset.range (h+1), p.coeff j * ∑ i : Fin (T+1), (T.choose i.val : ℝ) * w i * (i.val : ℝ)^j := by
    simp_rw [Polynomial.eval_eq_sum_range' (Nat.lt_succ_of_le hp), Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring
  rw [hsum, hsum]
  apply Finset.sum_congr rfl
  intro j hj
  rw [hpower j (Nat.le_of_lt_succ (Finset.mem_range.mp hj))]

theorem layerMask_moment_eq_of_power_moments (f : Fin (T+1) → ℝ) (μ : ℝ)
    (hμ : μ ∈ Set.Icc (0 : ℝ) 1) (hf : ∀ i, 0 ≤ f i)
    (hf₁ : ∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i = (2 : ℝ)^T)
    (hpower : ∀ j : ℕ, j ≤ h →
      (∑ i : Fin (T+1), (T.choose i.val : ℝ) * f i * (i.val : ℝ)^j) =
      ∑ i : Fin (T+1), (T.choose i.val : ℝ) * productLayerDensity T μ i * (i.val : ℝ)^j) :
    ∀ I : Finset (Fin T), I.card ≤ h → (layerMask f hf hf₁).moment I = μ^I.card := by
  let g := productLayerDensity T μ
  let hg := productLayerDensity_nonneg (T := T) hμ
  let hg₁ := productLayerDensity_normalized T μ
  let p := productMask (fun _ : Fin T => μ) (fun _ => hμ)
  have he (u : Row T) : (layerMask g hg hg₁).weight u = p.weight u := by
    have h := (layerMask_density g hg hg₁ u).trans (productMask_density_layer μ (fun _ => hμ) u).symm
    unfold MaskLaw.density at h
    exact mul_left_cancel₀ (by rw [cube_card]; positivity) h
  have hgm (I : Finset (Fin T)) : (layerMask g hg hg₁).moment I = μ^I.card := by
    unfold MaskLaw.moment
    simp only [he]
    change p.moment I = _
    rw [productMask_moment, Finset.prod_const]
  have hgs := (layerMask_moments_iff_system (h := h) g hg hg₁ μ).1 (fun I _ => hgm I)
  apply (layerMask_moments_iff_system (h := h) f hf hf₁ μ).2
  intro j hj
  have hfG := weightedLayer_polynomial_eq_of_power_moments f g hpower (layerMomentPolynomial T j)
    ((layerMomentPolynomial_natDegree_le T j).trans hj)
  have heval (i : Fin (T+1)) :
      (layerMomentPolynomial T j).eval (i.val : ℝ) = (layerPolynomial T i.val).coeff j :=
    layerMomentPolynomial_eval (Nat.le_of_lt_succ i.isLt) j
  simp only [heval] at hfG
  simpa only [← mul_assoc] using hfG.trans (by simpa only [← mul_assoc] using hgs j hj)

end Paper
