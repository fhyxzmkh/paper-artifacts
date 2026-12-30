import Paper.GainEnergy
import Paper.ExactBudget

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

noncomputable def uniformMask (T : ℕ) : MaskLaw T where
  weight _ := 1 / (Fintype.card (Row T) : ℝ)
  nonneg _ := by positivity
  mass := by simp

theorem averagedMask_maskWeight (q : MaskLaw T) (u : Row T) :
    (averagedMask q.channel).weight u = q.weight u := by
  have hcard : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  have hh (x : Row T) : q.channel.weight x (maskWith x u) = q.weight u :=
    congrArg q.weight (maskWith_involutive x u)
  simp only [averagedMask, uniformMean, hh, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hcard

theorem mask_of_pure_has_uniform_component (q : MaskLaw T) (ε : ℝ) (he : 0 < ε)
    (hp : PureLDP q.channel ε) :
    ∃ r : MaskLaw T, ∀ u, q.weight u =
      (1 / Real.exp ε) * (uniformMask T).weight u + (1 - 1 / Real.exp ε) * r.weight u := by
  let β := 1 / Real.exp ε
  have hβ : β < 1 := (div_lt_one (Real.exp_pos ε)).2 (Real.one_lt_exp_iff.2 he)
  have hd : 0 < 1 - β := sub_pos.2 hβ
  have hC : 0 < (Fintype.card (Row T) : ℝ) := by
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row T))
  have hl (u : Row T) : β * (uniformMask T).weight u ≤ q.weight u := by
    have hb := (averagedMask_density_bounds q.channel ε hp u).1
    change β ≤ (Fintype.card (Row T) : ℝ) * (averagedMask q.channel).weight u at hb
    rw [averagedMask_maskWeight] at hb
    change β * (1 / (Fintype.card (Row T) : ℝ)) ≤ _
    rw [mul_one_div]
    exact (div_le_iff₀ hC).2 (by simpa only [mul_comm] using hb)
  let r : MaskLaw T := {
    weight := fun u => (q.weight u - β * (uniformMask T).weight u) / (1 - β)
    nonneg := fun u => div_nonneg (sub_nonneg.mpr (hl u)) hd.le
    mass := by
      simp only [← Finset.sum_div, Finset.sum_sub_distrib, ← Finset.mul_sum,
        q.mass, (uniformMask T).mass, mul_one]
      exact div_self hd.ne'
  }
  refine ⟨r, fun u => ?_⟩
  change q.weight u = β * (uniformMask T).weight u +
    (1 - β) * ((q.weight u - β * (uniformMask T).weight u) / (1 - β))
  rw [mul_div_cancel₀ _ hd.ne']
  ring

theorem uniformMask_gain_zero (t : Fin T) : (uniformMask T).gain t = 0 := by
  have hw := walshChar_orthogonal ({t} : Finset (Fin T)) ∅
  have hn : ({t} : Finset (Fin T)) ≠ ∅ := by simp
  simp only [walshChar_empty, walshChar_singleton, mul_one, hn, ite_false] at hw
  simp only [MaskLaw.gain, uniformMask, ← Finset.mul_sum, hw, mul_zero]

theorem MaskLaw.abs_gain_le_one (q : MaskLaw T) (t : Fin T) : |q.gain t| ≤ 1 := by
  have h (u : Row T) : |q.weight u * sign (u t)| = q.weight u := by
    rw [abs_mul, abs_of_nonneg (q.nonneg u)]
    cases u t <;> simp [sign]
  unfold MaskLaw.gain
  exact (Finset.abs_sum_le_sum_abs _ _).trans (by simp only [h, q.mass, le_refl])

theorem mask_gain_le_one_sub_fair (q : MaskLaw T) (ε : ℝ) (he : 0 < ε)
    (hp : PureLDP q.channel ε) (t : Fin T) : |q.gain t| ≤ 1 - 1 / Real.exp ε := by
  obtain ⟨r, hr⟩ := mask_of_pure_has_uniform_component q ε he hp
  have hβ : 0 ≤ 1 - 1 / Real.exp ε :=
    sub_nonneg.mpr ((div_le_one (Real.exp_pos ε)).2 (Real.one_le_exp_iff.2 he.le))
  have hg : q.gain t = (1 - 1 / Real.exp ε) * r.gain t := by
    calc
      _ = (1 / Real.exp ε) * (uniformMask T).gain t +
          (1 - 1 / Real.exp ε) * r.gain t := by
        simp only [MaskLaw.gain, hr, add_mul, mul_assoc, Finset.sum_add_distrib, ← Finset.mul_sum]
      _ = _ := by simp [uniformMask_gain_zero]
  rw [hg, abs_mul, abs_of_nonneg hβ]
  simpa only [mul_one] using mul_le_mul_of_nonneg_left (r.abs_gain_le_one t) hβ

theorem productBit_fair_mixture (μ β : ℝ) (hβ : β < 1) (hμ : |μ| ≤ 1 - β) :
    ∃ r : Bool → ℝ, (∀ b, 0 ≤ r b) ∧ (∑ b, r b) = 1 ∧
      ∀ b : Bool, (if b then truthProb μ else 1 - truthProb μ) = β / 2 + (1 - β) * r b := by
  have hd : 0 < 1 - β := sub_pos.2 hβ
  have hl : -1 ≤ μ / (1 - β) := by
    apply (le_div_iff₀ hd).2
    linarith [(abs_le.mp hμ).1]
  have hu : μ / (1 - β) ≤ 1 := (div_le_one hd).2 (le_trans (le_abs_self _) hμ)
  refine ⟨fun b => if b then truthProb (μ / (1 - β)) else 1 - truthProb (μ / (1 - β)),
    ?_, ?_, ?_⟩
  · intro b
    cases b <;> simp [truthProb] <;> linarith
  · simp
  · intro b
    cases b <;> simp [truthProb] <;> field_simp [hd.ne'] <;> ring

theorem productMask_density (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) (u : Row T) :
    (productMask μ hμ).density u = ∏ t, (1 + μ t * sign (u t)) := by
  have hc : (Fintype.card (Row T) : ℝ) = ∏ _ : Fin T, (2 : ℝ) := by simp
  rw [MaskLaw.density, hc]
  change (∏ _ : Fin T, (2 : ℝ)) * (∏ t, if u t = true then truthProb (μ t) else 1 - truthProb (μ t)) = _
  rw [← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  cases u t <;> simp [truthProb, sign] <;> ring

theorem productMask_density_square (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) :
    uniformMean (fun u => ((productMask μ hμ).density u) ^ 2) = ∏ t, (1 + μ t ^ 2) := by
  have hb (t : Fin T) : (∑ b : Bool, (1 + μ t * sign b) * (1 + μ t * sign b)) =
      2 * (1 + μ t ^ 2) := by
    simp [sign]
    ring
  simp only [uniformMean, productMask_density, pow_two, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun t (b : Bool) => (1 + μ t * sign b) * (1 + μ t * sign b))]
  simp only [hb, Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    cube_card, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem productMask_matching_density_bound (Q : Channel T) (μ : Fin T → ℝ)
    (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) (ε : ℝ) (hp : PureLDP Q ε) (hc : Calibrated Q μ) :
    uniformMean (fun u => ((productMask μ hμ).density u) ^ 2) ≤ Real.exp (Real.exp ε - 1) := by
  rw [productMask_density_square]
  calc
    (∏ t, (1 + μ t ^ 2)) ≤ ∏ t, Real.exp (μ t ^ 2) :=
      Finset.prod_le_prod₀ (fun t _ => by positivity) (fun t _ => by
        simpa only [add_comm] using Real.add_one_le_exp (μ t ^ 2))
    _ ≤ _ := by
      rw [← Real.exp_sum]
      exact Real.exp_le_exp.mpr (calibrated_gain_energy Q μ ε hp hc)

end Paper