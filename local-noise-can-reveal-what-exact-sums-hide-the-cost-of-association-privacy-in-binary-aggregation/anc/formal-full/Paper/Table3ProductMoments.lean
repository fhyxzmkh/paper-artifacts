import Paper.Table3MomentBridge

open scoped BigOperators

set_option autoImplicit false

namespace Paper

noncomputable def table3ProductDensity (T h k : ℕ) : ℝ :=
  (table3RawNumer T h k : ℝ) / ((7 * table3DensityScale T h : ℕ) : ℝ)

theorem table3ProductDensity_eq {T h k : ℕ} (hT : 6 ≤ T) (hk : k ≤ T) :
    table3ProductDensity T h k =
      (1 - 6 / (T : ℝ))^k * (1 + 6 / (T : ℝ))^(T-k) := by
  have hTR : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have ha : 1 - 6 / (T : ℝ) = ((T : ℝ) - 6) / T := by field_simp
  have hb : 1 + 6 / (T : ℝ) = ((T : ℝ) + 6) / T := by field_simp
  have hs : 0 < (6 : ℝ)^h * (h.factorial : ℝ) := by positivity
  rw [ha, hb, div_pow, div_pow, div_mul_div_comm, ← pow_add, Nat.add_sub_of_le hk]
  unfold table3ProductDensity table3RawNumer table3DensityScale
  push_cast [Nat.cast_sub hT]
  field_simp [hTR.ne', hs.ne']

theorem table3ProductMask_density {T h : ℕ} (hT : 6 ≤ T)
    (hμ : ∀ _ : Fin T, 0 ≤ 6 / (T : ℝ) ∧ 6 / (T : ℝ) ≤ 1) (u : Row T) :
    (productMask (fun _ => 6 / (T : ℝ)) hμ).density u = table3ProductDensity T h (layerIndex u).val := by
  let μ : ℝ := 6 / (T : ℝ)
  let neg := negativeCoordinates u
  let k := (layerIndex u).val
  have hneg : neg.card = k := rfl
  have hk : k ≤ T := Nat.le_of_lt_succ (layerIndex u).isLt
  have hbit (t : Fin T) : (if u t = true then truthProb μ else 1 - truthProb μ) =
      if t ∈ neg then (1 - μ) / 2 else (1 + μ) / 2 := by
    cases hu : u t <;> simp [neg, negativeCoordinates, hu, truthProb]
    ring
  have hA : (Finset.univ.filter (fun t => t ∈ neg)) = neg := by simp
  have hB : (Finset.univ.filter (fun t => ¬ t ∈ neg)) = negᶜ := by ext t; simp
  rw [MaskLaw.density, cube_card, Nat.cast_pow, Nat.cast_ofNat]
  change (2 : ℝ)^T * (∏ t, if u t = true then truthProb μ else 1 - truthProb μ) =
    table3ProductDensity T h k
  simp_rw [hbit]
  rw [Finset.prod_ite, hA, hB, Finset.prod_const, Finset.prod_const, Finset.card_compl,
    Fintype.card_fin, hneg, table3ProductDensity_eq hT hk, div_pow, div_pow, div_mul_div_comm,
    ← pow_add, Nat.add_sub_of_le hk]
  change (2 : ℝ)^T * ((1 - μ)^k * (1 + μ)^(T-k) / (2 : ℝ)^T) =
    (1 - μ)^k * (1 + μ)^(T-k)
  field_simp

theorem table3_repair_mask_moments {T h : ℕ} {corrections : List (ℕ × ℤ)}
    (hT : 6 ≤ T) (hBounds : table3NodeBoundsCheck T h corrections = true)
    (hMom : table3MomentCheck T h corrections = true) :
    ∃ q : MaskLaw T, PureLDP q.channel 4 ∧
      (∀ u, q.density u = table3CorrectedDensity T h corrections (layerIndex u)) ∧
      ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = (6 / (T : ℝ))^I.card := by
  have hT' : 0 < T := by omega
  have hTR : 0 < (T : ℝ) := by exact_mod_cast hT'
  have hs : 0 < (table3DensityScale T h : ℝ) := by
    unfold table3DensityScale
    positivity
  let μ : ℝ := 6 / (T : ℝ)
  have hμ : ∀ _ : Fin T, 0 ≤ μ ∧ μ ≤ 1 :=
    fun _ => ⟨by dsimp [μ]; positivity, (div_le_one hTR).mpr (by exact_mod_cast hT)⟩
  let f := table3CorrectedDensity T h corrections
  let g (k : Fin (T+1)) := table3ProductDensity T h k.val
  have hD (k : Fin (T+1)) := table3CorrectedDensity_bounds hT' hBounds k
  have hf : ∀ k, 0 ≤ f k := fun k => (by norm_num : (0 : ℝ) ≤ 1/7).trans (hD k).1
  have hg (k : Fin (T+1)) : 0 ≤ g k := by unfold g table3ProductDensity; positivity
  have hmF := table3CorrectedDensity_normalized hT hMom
  have hmG : ∑ k, (T.choose k.val : ℝ) * g k = (2 : ℝ)^T := by
    unfold g table3ProductDensity
    simp_rw [← mul_div_assoc]
    rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i => (T.choose i : ℝ) * (table3RawNumer T h i : ℝ)),
      table3_rawMass_sum_real hT]
    push_cast
    field_simp [hs.ne']
  let q := layerMask f hf hmF
  let rawQ := layerMask g hg hmG
  let p := productMask (fun _ => μ) hμ
  have hWeight (u : Row T) : rawQ.weight u = p.weight u := by
    have hEq : rawQ.density u = p.density u :=
      (layerMask_density g hg hmG u).trans (table3ProductMask_density hT hμ u).symm
    unfold MaskLaw.density at hEq
    exact mul_left_cancel₀ (by rw [cube_card]; positivity) hEq
  have hRaw (I : Finset (Fin T)) : rawQ.moment I = μ^I.card := by
    have hM : rawQ.moment I = p.moment I := by
      unfold MaskLaw.moment
      simp only [hWeight]
    rw [hM, productMask_moment, Finset.prod_const]
  have hSystem := (layerMask_moments_iff_system (h := h) g hg hmG μ).mp (fun I _ => hRaw I)
  have hε : (7 : ℝ) ≤ Real.exp 4 * (1 / 7 : ℝ) := by
    linarith [exactTable3_likelihood_bound]
  refine ⟨q, layerMask_pureLDP_of_bounds f hf hmF _ _ 4 (fun k => (hD k).1)
    (fun k => (hD k).2) hε, layerMask_density f hf hmF, ?_⟩
  apply (layerMask_moments_iff_system (h := h) f hf hmF μ).2
  intro j hj
  have hFsym (k : Fin (T+1)) :
      (T.choose k.val : ℝ) * (f k * (layerPolynomial T k.val).coeff j) =
        (table3CorrectedMass T h corrections k.val : ℝ) *
          (layerPolynomial T k.val).coeff j / ((7 * table3DensityScale T h : ℕ) : ℝ) := by
    rw [← mul_assoc, table3CorrectedDensity_weighted hT', div_mul_eq_mul_div]
  have hGsym (k : Fin (T+1)) :
      (T.choose k.val : ℝ) * (g k * (layerPolynomial T k.val).coeff j) =
        (T.choose k.val : ℝ) * (table3RawNumer T h k.val : ℝ) *
          (layerPolynomial T k.val).coeff j / ((7 * table3DensityScale T h : ℕ) : ℝ) := by
    unfold g table3ProductDensity
    ring
  calc
    _ = (∑ i ∈ Finset.range (T+1), (table3CorrectedMass T h corrections i : ℝ) *
        (layerPolynomial T i).coeff j) / ((7 * table3DensityScale T h : ℕ) : ℝ) := by
      simp_rw [hFsym]
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i =>
        (table3CorrectedMass T h corrections i : ℝ) * (layerPolynomial T i).coeff j)]
    _ = (∑ i ∈ Finset.range (T+1), (T.choose i : ℝ) *
        (table3RawNumer T h i : ℝ) * (layerPolynomial T i).coeff j) /
          ((7 * table3DensityScale T h : ℕ) : ℝ) := by
      rw [table3_layerCoefficients_of_check hMom hj]
    _ = ∑ k : Fin (T+1), (T.choose k.val : ℝ) * (g k * (layerPolynomial T k.val).coeff j) := by
      simp_rw [hGsym]
      rw [← Finset.sum_div, Fin.sum_univ_eq_sum_range (fun i =>
        (T.choose i : ℝ) * (table3RawNumer T h i : ℝ) * (layerPolynomial T i).coeff j)]
    _ = _ := hSystem j hj

end Paper
