import Paper.FinitePair16Root
import Paper.DiscreteHermiteLayer
import Paper.LayerDegree

open scoped BigOperators

set_option autoImplicit false
set_option maxHeartbeats 1100000
set_option maxRecDepth 16384

namespace Paper

namespace FinitePair16

private def phi (j : Fin 2) (i : Fin 17) : ℚ :=
  let s := 16 - 2 * (i.val : ℚ)
  if j = 0 then s/16 else (s^2-16)/240

private def layerCoeff (k j : ℕ) : ℚ :=
  ∑ i ∈ Finset.range (j+1), (-2 : ℚ)^i * (k.choose i : ℚ) * ((16-i).choose (j-i) : ℚ)

private theorem layerCoefficients_checked :
    ∀ j : Fin 2, ∀ i : Fin 17,
      layerCoeff i.val (j.val+1) = ((16 : ℕ).choose (j.val+1) : ℚ) * phi j i := by
  decide +kernel

private theorem layerCoefficients (j : Fin 2) (i : Fin 17) :
    (layerPolynomial 16 i.val).coeff (j.val+1) =
      ((16 : ℕ).choose (j.val+1) : ℝ) * (phi j i : ℝ) := by
  rw [layerPolynomial_coeff_expanded (Nat.le_of_lt_succ i.isLt)]
  have h := congrArg (fun x : ℚ => (x : ℝ)) (layerCoefficients_checked j i)
  simpa [layerCoeff, Rat.cast_sum] using h

private theorem ref_sum : ∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) = 65536 := by
  exact_mod_cast (by decide +kernel : ∑ i : Fin 17, (16 : ℕ).choose i.val = 65536)

private theorem ref_tail_sum :
    (∑ i : Fin 17, if i.val ≤ 4 then ((16 : ℕ).choose i.val : ℝ) else 0) = 2517 := by
  exact_mod_cast (by decide +kernel :
    (∑ i : Fin 17, if i.val ≤ 4 then (16 : ℕ).choose i.val else 0) = 2517)

private theorem ref_phi_sum (j : Fin 2) :
    ∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) * (phi j i : ℝ) = 0 := by
  have h : ∀ j : Fin 2, ∑ i : Fin 17, ((16 : ℕ).choose i.val : ℚ) * phi j i = 0 := by decide +kernel
  simpa only [Rat.cast_sum, Rat.cast_natCast, Rat.cast_mul, Rat.cast_zero] using
    congrArg (fun x : ℚ => (x : ℝ)) (h j)

private theorem ref_phi_tail_sum (j : Fin 2) :
    ∑ i : Fin 17, (if i.val ≤ 4 then ((16 : ℕ).choose i.val : ℝ) * (phi j i : ℝ) else 0) =
      if j = 0 then 1365 else 637 := by
  have h : ∀ j : Fin 2, ∑ i : Fin 17,
      (if i.val ≤ 4 then ((16 : ℕ).choose i.val : ℚ) * phi j i else 0) =
        if j = 0 then 1365 else 637 := by decide +kernel
  have h' := congrArg (fun x : ℚ => (x : ℝ)) (h j)
  by_cases hj : j = 0
  · subst j
    simp only [ite_true] at h' ⊢
    push_cast [apply_ite] at h'
    exact h'
  · simp only [ite_eq_right hj] at h' ⊢
    push_cast [apply_ite] at h'
    exact h'

private noncomputable def layerWeight (R x : ℝ) (i : Fin 17) : ℝ :=
  if i.val ≤ 4 then R else if i.val = 5 then x else 1

private theorem centered_layer_sum (j : Fin 2) (R x g : ℝ) :
    (∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) * layerWeight R x i *
      ((phi j i : ℝ) - g^(j.val+1))) =
        if j = 0 then (x-1)*firstFree g - firstRest g R
        else (x-1)*secondFree g - secondRest g R := by
  let B (i : Fin 17) := ((16 : ℕ).choose i.val : ℝ)
  let f (i : Fin 17) := B i * ((phi j i : ℝ) - g^(j.val+1))
  have h (i : Fin 17) :
      B i * layerWeight R x i * ((phi j i : ℝ) - g^(j.val+1)) =
        f i + (R-1)*(if i.val ≤ 4 then f i else 0) +
          (x-1)*(if i = (5 : Fin 17) then f i else 0) := by
    have he : i.val = 5 ↔ i = (5 : Fin 17) := by
      constructor
      · intro h
        exact Fin.ext h
      · intro h
        exact congrArg Fin.val h
    by_cases ha : i.val ≤ 4
    · have hn : i.val ≠ 5 := by omega
      simp only [layerWeight, ha, ite_true, ite_eq_right (mt he.mpr hn), f, mul_zero, add_zero]
      ring
    · by_cases hb : i.val = 5
      · have hv := he.mp hb
        subst i
        norm_num [layerWeight, f]
        ring
      · simp only [layerWeight, ite_eq_right ha, ite_eq_right hb, ite_eq_right (mt he.mpr hb),
          mul_zero, add_zero, mul_one, f]
  change (∑ i, B i * layerWeight R x i * ((phi j i : ℝ) - g^(j.val+1))) = _
  simp_rw [h, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  have hAll : (∑ i, f i) = -65536 * g^(j.val+1) := by
    unfold f B
    rw [show (∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) *
        ((phi j i : ℝ) - g^(j.val+1))) =
        (∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) * (phi j i : ℝ)) -
          (∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ)) * g^(j.val+1) by
      simp only [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul]]
    rw [ref_phi_sum,ref_sum]
    ring
  have hTail : (∑ i, if i.val ≤ 4 then f i else 0) =
      (if j = 0 then 1365 else 637) - 2517*g^(j.val+1) := by
    have he (i : Fin 17) : (if i.val ≤ 4 then f i else 0) =
        (if i.val ≤ 4 then B i*(phi j i : ℝ) else 0) -
          (if i.val ≤ 4 then B i else 0)*g^(j.val+1) := by split <;> simp [f, mul_sub, *]
    simp_rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul]
    dsimp only [B]
    rw [ref_phi_tail_sum,ref_tail_sum]
  rw [hAll, hTail]
  have hChoose : (16 : ℕ).choose 5 = 4368 := by decide +kernel
  fin_cases j <;> norm_num [f, B, phi, firstFree, secondFree, firstRest, secondRest, hChoose] <;> ring

theorem channel_of_root {g x : ℝ} (hg : g ∈ Set.Icc gainLo gainHi)
    (hx : x ∈ Set.Icc (1 : ℝ) (Real.exp 4))
    (hFirst : (x-1)*firstFree g = firstRest g (Real.exp 4))
    (hSecond : (x-1)*secondFree g = secondRest g (Real.exp 4)) :
    FiniteFrontierCertificate 16 2 g := by
  let R := Real.exp 4
  let w := layerWeight R x
  have hR : 1 ≤ R := Real.one_le_exp_iff.2 (by norm_num)
  have hBox (i : Fin 17) : w i ∈ Set.Icc (1 : ℝ) R := by
    unfold w layerWeight
    split
    · exact ⟨hR, le_rfl⟩
    · split
      · exact hx
      · exact ⟨le_rfl,hR⟩
  have hc (j : Fin 2) :
      ∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) * w i * ((phi j i : ℝ) - g^(j.val+1)) = 0 := by
    rw [centered_layer_sum]
    split <;> simp only [R,hFirst,hSecond,sub_self]
  let S : ℝ := ∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) * w i
  have hS : 0 < S := by
    unfold S
    exact Finset.sum_pos (fun i _ => mul_pos
      (by exact_mod_cast Nat.choose_pos (Nat.le_of_lt_succ i.isLt))
      (zero_lt_one.trans_le (hBox i).1)) Finset.univ_nonempty
  have hmom (j : ℕ) (hj₀ : 0 < j) (hj₁ : j ≤ 2) :
      weightedDiscreteHermite 16 j w = (4*g)^j := by
    have hj : j-1 < 2 := by omega
    let h : Fin 2 := ⟨j-1,hj⟩
    have he : h.val+1 = j := by dsimp only [h]; omega
    have hSum :
        ∑ i : Fin 17, ((16 : ℕ).choose i.val : ℝ) * w i * (phi h i : ℝ) = S * g^j := by
      have h₀ := hc h
      simp only [he, mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul] at h₀
      exact sub_eq_zero.mp h₀
    have hj' : j ≤ 16 := by omega
    have hChoose : ((16 : ℕ).choose j : ℝ) ≠ 0 := by exact_mod_cast (Nat.choose_pos hj').ne'
    have hCoeff (i : Fin 17) :
        (layerPolynomial 16 i.val).coeff j = ((16 : ℕ).choose j : ℝ) * (phi h i : ℝ) := by
      simpa only [he] using layerCoefficients h i
    apply (div_eq_iff hS.ne').2
    have hterm (i : Fin 17) :
        ((16 : ℕ).choose i.val : ℝ) * (w i * discreteHermiteLayer 16 j i) =
          4^j * (((16 : ℕ).choose i.val : ℝ) * w i * (phi h i : ℝ)) := by
      unfold discreteHermiteLayer
      rw [hCoeff, show Real.sqrt (↑(16 : ℕ) : ℝ) = 4 by norm_num]
      field_simp
    change (∑ i, ((16 : ℕ).choose i.val : ℝ) * (w i * discreteHermiteLayer 16 j i)) = _
    simp only [hterm, ← Finset.mul_sum, hSum, mul_pow]
    ring
  obtain ⟨q,hSymm,hPriv,hMom⟩ := exists_layer_mask_of_weightedDiscreteHermite
    (by decide : 0 < 16) (show 2 ≤ 16 by decide) w hBox hmom
  have hg' : 0 < g := (by norm_num [gainLo] : (0 : ℝ) < gainLo).trans_le hg.1
  have hgEq : (4*g)/Real.sqrt (16 : ℝ) = g := by norm_num
  have hM (I : Finset (Fin 16)) (hI : I.card ≤ 2) : q.moment I = g^I.card := by
    simpa only [Nat.cast_ofNat, hgEq] using hMom I hI
  refine ⟨q,hSymm,hPriv,?_,hM⟩
  exact (q.channel_calibrated_iff _).2 fun t => ⟨hg', by
    simpa only [MaskLaw.moment_singleton, Finset.card_singleton, pow_one] using hM {t} (by simp)⟩


theorem exists_channel_at_root :
    ∃ g ∈ Set.Icc gainLo gainHi, FiniteFrontierCertificate 16 2 g := by
  obtain ⟨g,hg,x,hx,hFirst,hSecond⟩ := root_and_weight
  exact ⟨g,hg,channel_of_root hg hx hFirst hSecond⟩
end FinitePair16

/-- The exact real gain of the fractional-threshold construction hidden by the last digit
of the frozen T=16 order-two proposal. -/
noncomputable def pairGain16 : ℝ := Classical.choose FinitePair16.root_and_weight

theorem pairGain16_bounds : pairGain16 ∈ Set.Icc FinitePair16.gainLo FinitePair16.gainHi :=
  (Classical.choose_spec FinitePair16.root_and_weight).1

theorem pairGain16_root :
    ∃ x ∈ Set.Icc (1 : ℝ) (Real.exp 4),
      (x-1)*FinitePair16.firstFree pairGain16 = FinitePair16.firstRest pairGain16 (Real.exp 4) ∧
        (x-1)*FinitePair16.secondFree pairGain16 = FinitePair16.secondRest pairGain16 (Real.exp 4) :=
  (Classical.choose_spec FinitePair16.root_and_weight).2

theorem pairChannel16 : FiniteFrontierCertificate 16 2 pairGain16 := by
  obtain ⟨x,hx,hFirst,hSecond⟩ := pairGain16_root
  exact FinitePair16.channel_of_root pairGain16_bounds hx hFirst hSecond

end Paper


