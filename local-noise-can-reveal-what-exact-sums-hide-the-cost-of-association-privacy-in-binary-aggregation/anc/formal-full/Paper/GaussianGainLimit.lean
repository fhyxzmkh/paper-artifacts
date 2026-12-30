import Paper.RepeatedGainMass
import Paper.WalshLevelGaussian
import Paper.MixedRate

open Filter Topology

set_option autoImplicit false

namespace Paper

variable {T j : ℕ}

private abbrev DistinctGainWord (T j : ℕ) := {w : Fin j → Fin T // Function.Injective w}

private abbrev GainCoordinateSet (T j : ℕ) :=
  (Finset.univ : Finset (Fin T)).powersetCard j

private def gainWord_support (w : DistinctGainWord T j) : GainCoordinateSet T j :=
  ⟨Finset.univ.image w.val, Finset.mem_powersetCard.2 ⟨Finset.subset_univ _, by
    rw [Finset.card_image_of_injective _ w.property, Finset.card_univ, Fintype.card_fin]⟩⟩

private noncomputable def gainWord_supportOrder (w : DistinctGainWord T j) :
    Fin j ≃ (gainWord_support w).val := by
  let f (i : Fin j) : (gainWord_support w).val :=
    ⟨w.val i, Finset.mem_image.2 ⟨i, Finset.mem_univ _, rfl⟩⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => w.property (congrArg Subtype.val h), ?_⟩
  intro a
  obtain ⟨i,_,hi⟩ := Finset.mem_image.1 a.property
  exact ⟨i, Subtype.ext hi⟩

private noncomputable def distinctGainWordEquiv (T j : ℕ) :
    DistinctGainWord T j ≃ (Σ I : GainCoordinateSet T j, Fin j ≃ I.val) where
  toFun w := ⟨gainWord_support w, gainWord_supportOrder w⟩
  invFun p := ⟨fun i => (p.2 i).val, fun _ _ h => p.2.injective (Subtype.ext h)⟩
  left_inv w := by apply Subtype.ext; rfl
  right_inv p := by
    obtain ⟨I,e⟩ := p
    have hI : gainWord_support
        (⟨fun i => (e i).val, fun _ _ h => e.injective (Subtype.ext h)⟩ : DistinctGainWord T j) = I := by
      apply Subtype.ext
      ext t
      constructor
      · intro ht
        obtain ⟨i,_,rfl⟩ := Finset.mem_image.1 ht
        exact (e i).property
      · intro ht
        obtain ⟨i,hi⟩ := e.surjective ⟨t,ht⟩
        exact Finset.mem_image.2 ⟨i, Finset.mem_univ _, congrArg Subtype.val hi⟩
    have hOrder {A B : GainCoordinateSet T j} (h : A = B)
        (u : Fin j ≃ A.val) (v : Fin j ≃ B.val) (he : ∀ i, (u i).val = (v i).val) : HEq u v := by
      subst B
      exact heq_of_eq (Equiv.ext fun i => Subtype.ext (he i))
    exact Sigma.ext hI (hOrder hI _ _ (fun _ => rfl))

private theorem card_gainOrders (I : GainCoordinateSet T j) :
    Fintype.card (Fin j ≃ I.val) = j.factorial := by
  have hI : I.val.card = j := (Finset.mem_powersetCard.1 I.property).2
  let e : I.val ≃ Fin j := Fintype.equivOfCardEq (by simp [hI])
  rw [Fintype.card_congr (Equiv.equivCongr (Equiv.refl (Fin j)) e), Fintype.card_perm,
    Fintype.card_fin]

theorem distinctGainWord_sum (μ : Fin T → ℝ) (j : ℕ) :
    (∑ w : Fin j → Fin T, if Function.Injective w then ∏ t, μ (w t) else 0) =
      (j.factorial : ℝ) * ∑ I ∈ (Finset.univ : Finset (Fin T)).powersetCard j, ∏ t ∈ I, μ t := by
  classical
  let D : (Fin j → Fin T) → ℝ := fun w => ∏ t, μ (w t)
  rw [← Finset.sum_filter]
  calc
    _ = ∑ w : DistinctGainWord T j, D w.val := Finset.sum_subtype _ (fun w => by simp) D
    _ = ∑ p : (Σ I : GainCoordinateSet T j, Fin j ≃ I.val), ∏ t ∈ p.1.val, μ t := by
      apply Fintype.sum_equiv (distinctGainWordEquiv T j)
      intro w
      change D w.val = ∏ t ∈ Finset.univ.image w.val, μ t
      rw [Finset.prod_image w.property.injOn]
    _ = ∑ I : GainCoordinateSet T j, ∑ _e : Fin j ≃ I.val, ∏ t ∈ I.val, μ t :=
      by rw [Fintype.sum_sigma]
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, card_gainOrders, nsmul_eq_mul, ← Finset.mul_sum]
      congr 1
      exact Finset.sum_coe_sort ((Finset.univ : Finset (Fin T)).powersetCard j)
        (fun I : Finset (Fin T) => ∏ t ∈ I, μ t)

noncomputable def walshLevelGainFactor (T j : ℕ) : ℝ :=
  (T : ℝ)^j / ((j.factorial : ℝ) * (T.choose j : ℝ))

theorem tendsto_walshLevelGainFactor (j : ℕ) :
    Tendsto (fun T : ℕ => walshLevelGainFactor T j) atTop (𝓝 1) := by
  have hInv : Tendsto (fun T : ℕ => (T : ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  have hOne (k : ℕ) : Tendsto (fun T : ℕ => 1 - (k : ℝ) / (T : ℝ)) atTop (𝓝 1) := by
    simpa [div_eq_mul_inv] using (tendsto_const_nhds (x := (1 : ℝ))).sub (hInv.const_mul (k : ℝ))
  have hProd : Tendsto (fun T : ℕ => ∏ k ∈ Finset.range j, (1 - (k : ℝ) / (T : ℝ))) atTop (𝓝 1) := by
    simpa using tendsto_finsetProd (Finset.range j) (fun k _ => hOne k)
  have hLimit := hProd.inv₀ (by norm_num : (1 : ℝ) ≠ 0)
  simp only [inv_one] at hLimit
  apply hLimit.congr'
  filter_upwards [eventually_ge_atTop (max 1 j)] with T hT
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast (show 0 < T by omega)
  have hProdEq : (∏ k ∈ Finset.range j, (1 - (k : ℝ) / (T : ℝ))) =
      ((j.factorial : ℝ) * (T.choose j : ℝ)) / (T : ℝ)^j := by
    calc
      _ = ∏ k ∈ Finset.range j, ((T-k : ℕ) : ℝ) / (T : ℝ) := by
        apply Finset.prod_congr rfl
        intro k hk
        have hkt : k ≤ T := by have h := Finset.mem_range.1 hk; omega
        rw [one_sub_div hT₀.ne', Nat.cast_sub hkt]
      _ = _ := by
        rw [Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, ← Nat.cast_prod,
          ← Nat.descFactorial_eq_prod_range, Nat.descFactorial_eq_factorial_mul_choose, Nat.cast_mul]
  rw [hProdEq, inv_div]
  rfl

theorem averagedMask_expected_walshLevel_eq (Q : Channel T) (μ : Fin T → ℝ) (hT : 0 < T)
    (j : ℕ) (hj : j ≤ T) :
    (∑ u, (averagedMask Q).weight u * normalizedWalshLevel j u) =
      walshLevelGainFactor T j *
        ((((∑ a, μ a) / Real.sqrt (T : ℝ))^j) + scaledMixedMomentGap Q μ j -
          normalizedRepeatedGainMass μ j) := by
  let s := Real.sqrt (T : ℝ)
  let C : ℝ := T.choose j
  let F : ℝ := j.factorial
  let J := (Finset.univ : Finset (Fin T)).powersetCard j
  let A := ∑ I ∈ J, (averagedMask Q).moment I
  let B := ∑ I ∈ J, ∏ t ∈ I, μ t
  have hT₀ : 0 < (T : ℝ) := by exact_mod_cast hT
  have hs : 0 < s := Real.sqrt_pos.2 hT₀
  have hsJ : s^j ≠ 0 := pow_ne_zero _ hs.ne'
  have hC : C ≠ 0 := by unfold C; exact_mod_cast (Nat.choose_pos hj).ne'
  have hF : F ≠ 0 := by unfold F; exact_mod_cast (Nat.factorial_pos j).ne'
  have hWalsh : (∑ u, (averagedMask Q).weight u * walshLevelSum j u) = A := by
    simp only [walshLevelSum, Finset.mul_sum, A, J, MaskLaw.moment]
    rw [Finset.sum_comm]
  have hLeft : (∑ u, (averagedMask Q).weight u * normalizedWalshLevel j u) = s^j / C * A := by
    rw [← hWalsh, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro u _
    unfold normalizedWalshLevel s C
    ring
  have hGain : ((∑ a, μ a) / s)^j = F * B / s^j + normalizedRepeatedGainMass μ j := by
    rw [normalizedGainPower_split, distinctGainWord_sum]
  have hGap : scaledMixedMomentGap Q μ j = F / s^j * (A-B) := by
    unfold scaledMixedMomentGap s F A B J
    rw [Finset.powersetCard_eq_filter, Finset.powerset_univ, Finset.sum_sub_distrib]
  have hs₂ : s^2 = (T : ℝ) := Real.sq_sqrt hT₀.le
  have hFactor : walshLevelGainFactor T j = (s^j)^2 / (F*C) := by
    unfold walshLevelGainFactor F C
    rw [← hs₂, ← pow_mul, ← pow_mul, Nat.mul_comm 2 j]
  rw [hLeft, hFactor, hGap]
  change s^j / C * A = (s^j)^2 / (F*C) *
    (((∑ a, μ a) / s)^j + F/s^j*(A-B) - normalizedRepeatedGainMass μ j)
  rw [hGain]
  field_simp [hsJ, hF, hC]
  ring

theorem averagedMask_expected_walshLevel_one (Q : Channel T) {μ : Fin T → ℝ} (hT : 0 < T)
    (hc : Calibrated Q μ) :
    (∑ u, (averagedMask Q).weight u * normalizedWalshLevel 1 u) = (∑ t, μ t) / Real.sqrt (T : ℝ) := by
  simp_rw [normalizedWalshLevel_one hT, normalizedSignSum, ← mul_div_assoc, ← Finset.sum_div, Finset.mul_sum]
  rw [Finset.sum_comm]
  congr 1
  apply Finset.sum_congr rfl
  intro t _
  change (averagedMask Q).gain t = μ t
  exact averagedMask_gain Q μ hc t

theorem tendsto_averagedMask_expected_walshLevel_of_mixedGap {T : ℕ → ℕ}
    (hT : ∀ n, 0 < T n) (hTend : Tendsto T atTop atTop)
    (Q : ∀ n, Channel (T n)) (μ : ∀ n, Fin (T n) → ℝ) {ε : ℝ} (hε : 0 ≤ ε)
    (hQ : ∀ n, PureLDP (Q n) ε) (hc : ∀ n, Calibrated (Q n) (μ n))
    (j : ℕ) (hj : 0 < j) {m : ℝ}
    (hGain : Tendsto (fun n => (∑ a, μ n a) / Real.sqrt (T n : ℝ)) atTop (𝓝 m))
    (hGap : 2 ≤ j → Tendsto (fun n => scaledMixedMomentGap (Q n) (μ n) j) atTop (𝓝 0)) :
    Tendsto (fun n => ∑ u, (averagedMask (Q n)).weight u * normalizedWalshLevel j u)
      atTop (𝓝 (m^j)) := by
  rcases Nat.exists_eq_succ_of_ne_zero hj.ne' with ⟨j,rfl⟩
  cases j with
  | zero =>
      change Tendsto (fun n => ∑ u, (averagedMask (Q n)).weight u * normalizedWalshLevel 1 u)
        atTop (𝓝 (m^1))
      simp_rw [averagedMask_expected_walshLevel_one _ (hT _) (hc _), pow_one]
      exact hGain
  | succ j =>
      change Tendsto (fun n => ∑ u, (averagedMask (Q n)).weight u * normalizedWalshLevel (j+2) u)
        atTop (𝓝 (m^(j+2)))
      have hS := hGain.pow (j+2)
      have hM := hGap (by omega)
      let A : ℝ := ((j+2).choose 2 : ℝ) * (Real.exp ε - 1) * (Real.sqrt (Real.exp ε - 1))^j
      have hInv : Tendsto (fun n : ℕ => (T n : ℝ)⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp hTend)
      have hRep : Tendsto (fun n => normalizedRepeatedGainMass (μ n) (j+2)) atTop (𝓝 0) := by
        apply squeeze_zero (fun n => normalizedRepeatedGainMass_nonneg (μ n) (fun t => ((hc n) t).1.le) _)
          (fun n => normalizedRepeatedGainMass_calibrated_le (Q n) (μ n) hε (hT n) (hQ n) (hc n) j)
        simpa [div_eq_mul_inv] using hInv.const_mul A
      have hL := ((tendsto_walshLevelGainFactor (j+2)).comp hTend).mul ((hS.add hM).sub hRep)
      simp only [add_zero, sub_zero, one_mul] at hL
      refine hL.congr' ?_
      filter_upwards [hTend.eventually (eventually_ge_atTop (j+2))] with n hn
      exact (averagedMask_expected_walshLevel_eq (Q n) (μ n) (hT n) (j+2) hn).symm

end Paper
