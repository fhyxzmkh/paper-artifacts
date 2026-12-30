import Paper.ExactBridge
import Paper.Experiment
import Mathlib.Analysis.SpecialFunctions.Artanh

open scoped BigOperators

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

/-- The channel formed by independent randomized responses is an input-independent mask. -/
noncomputable def productMask (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) : MaskLaw T where
  weight u := ∏ t, if u t = true then truthProb (μ t) else 1 - truthProb (μ t)
  nonneg u := Finset.prod_nonneg fun t _ => by
    unfold truthProb
    split <;> linarith [(hμ t).1, (hμ t).2]
  mass := by
    classical
    let f (t : Fin T) (b : Bool) := if b = true then truthProb (μ t) else 1 - truthProb (μ t)
    change (∑ u : Row T, ∏ t, f t (u t)) = 1
    rw [← Fintype.prod_sum f]
    have h (t : Fin T) : (∑ b, f t b) = 1 := by simp [f]
    simp only [h, Finset.prod_const_one]

theorem productMask_independentResponse (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) :
    IndependentResponse (productMask μ hμ).channel μ := by
  intro x y
  change (∏ t, if maskWith x y t = true then truthProb (μ t) else 1 - truthProb (μ t)) = _
  apply Finset.prod_congr rfl
  intro t _
  cases hx : x t <;> cases hy : y t <;> simp [ExactHiding.bit, maskWith, hx, hy]

private theorem channel_eq_of_weight_eq (Q Q' : Channel T) (h : Q.weight = Q'.weight) :
    Q = Q' := by
  cases Q
  cases Q'
  cases h
  rfl

theorem IndependentResponse.eq_productMask {Q : Channel T} {μ : Fin T → ℝ}
    (h : IndependentResponse Q μ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) :
    Q = (productMask μ hμ).channel := by
  apply channel_eq_of_weight_eq
  funext x y
  exact (h x y).trans ((productMask_independentResponse μ hμ) x y).symm

theorem productMask_gain (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1) (t : Fin T) :
    (productMask μ hμ).gain t = μ t := by
  classical
  let bitWeight (s : Fin T) (b : Bool) :=
    if b = true then truthProb (μ s) else 1 - truthProb (μ s)
  let factor (s : Fin T) (b : Bool) := bitWeight s b * (if s = t then sign b else 1)
  change (∑ u : Row T, (∏ s, bitWeight s (u s)) * sign (u t)) = μ t
  calc
    _ = ∑ u : Row T, ∏ s, factor s (u s) := by
      apply Finset.sum_congr rfl
      intro u _
      change _ = ∏ s, bitWeight s (u s) * (if s = t then sign (u s) else 1)
      rw [Finset.prod_mul_distrib,
        Finset.prod_eq_single t (f := fun s => if s = t then sign (u s) else 1)]
      · simp
      · intro s _ hs
        simp [hs]
      · simp
    _ = ∏ s, ∑ b, factor s b := (Fintype.prod_sum factor).symm
    _ = μ t := by
      rw [Finset.prod_eq_single t]
      · simp [factor, bitWeight, sign, truthProb]
        ring
      · intro s _ hs
        simp [factor, bitWeight, hs]
      · simp

theorem productMask_calibrated (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (hPos : ∀ t, 0 < μ t) : Calibrated (productMask μ hμ).channel μ :=
  (MaskLaw.channel_calibrated_iff _ _).mpr fun t => ⟨hPos t, productMask_gain μ hμ t⟩

private theorem exp_budget_factor {μ : ℝ} (h0 : 0 < μ) (h1 : μ < 1) :
    Real.exp (2 * Real.artanh μ) * (1 - truthProb μ) = truthProb μ := by
  have h : μ ∈ Set.Icc (-1 : ℝ) 1 := ⟨by linarith, h1.le⟩
  have hp : 0 < (1 + μ) / (1 - μ) := div_pos (by linarith) (by linarith)
  rw [Real.artanh_eq_half_log h, show (2 : ℝ) * (1 / 2 * Real.log ((1 + μ) / (1 - μ))) =
    Real.log ((1 + μ) / (1 - μ)) by ring, Real.exp_log hp]
  unfold truthProb
  field_simp [show 1 - μ ≠ 0 by linarith]
  ring

/-- For a product response, the single-row privacy loss is the sum of log odds. -/
theorem IndependentResponse.pureLDP_iff {Q : Channel T} {μ : Fin T → ℝ} (ε : ℝ)
    (hInd : IndependentResponse Q μ) (hμ : ∀ t, 0 < μ t ∧ μ t < 1) :
    PureLDP Q ε ↔ (∑ t, 2 * Real.artanh (μ t)) ≤ ε := by
  classical
  let p (t : Fin T) := truthProb (μ t)
  let E (t : Fin T) := Real.exp (2 * Real.artanh (μ t))
  have hp0 (t : Fin T) : 0 < 1 - p t := by
    dsimp [p, truthProb]
    linarith [(hμ t).2]
  have hp1 (t : Fin T) : 1 - p t ≤ p t := by
    dsimp [p, truthProb]
    linarith [(hμ t).1]
  have hf (t : Fin T) : E t * (1 - p t) = p t :=
    exp_budget_factor (hμ t).1 (hμ t).2
  have hProd : (∏ t, p t) = Real.exp (∑ t, 2 * Real.artanh (μ t)) * (∏ t, (1 - p t)) := by
    rw [Real.exp_sum, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl (fun t _ => (hf t).symm)
  constructor
  · intro hPriv
    let x : Row T := fun _ => true
    let x' : Row T := fun _ => false
    have hp := hPriv x x' x
    rw [hInd x x, hInd x' x] at hp
    have hp' : (∏ t, p t) ≤ Real.exp ε * ∏ t, (1 - p t) := by
      simpa [p, ExactHiding.bit, x, x'] using hp
    rw [hProd] at hp'
    exact Real.exp_le_exp.mp ((mul_le_mul_iff_left₀ (Finset.prod_pos fun t _ => hp0 t)).mp hp')
  · intro hε x x' y
    rw [hInd x y, hInd x' y]
    have hExp := Real.exp_le_exp.mpr hε
    have bounds (a b : Row T) (t : Fin T) :
        1 - p t ≤ ExactHiding.bit p a b t ∧ ExactHiding.bit p a b t ≤ p t := by
      unfold ExactHiding.bit
      split <;> exact ⟨by first | exact hp1 t | rfl, by first | exact hp1 t | rfl⟩
    have hn (t : Fin T) : 0 ≤ ExactHiding.bit p x' y t :=
      (hp0 t).le.trans (bounds x' y t).1
    calc
      _ ≤ ∏ t, p t := Finset.prod_le_prod₀
        (fun t _ => (hp0 t).le.trans (bounds x y t).1) (fun t _ => (bounds x y t).2)
      _ = Real.exp (∑ t, 2 * Real.artanh (μ t)) * (∏ t, (1 - p t)) := hProd
      _ ≤ Real.exp ε * ∏ t, ExactHiding.bit p x' y t :=
        mul_le_mul hExp
          (Finset.prod_le_prod₀ (fun t _ => (hp0 t).le) (fun t _ => (bounds x' y t).1))
          (Finset.prod_nonneg fun t _ => (hp0 t).le) (Real.exp_nonneg ε)

noncomputable def equalGain (ε : ℝ) (T : ℕ) : ℝ :=
  Real.tanh (ε / (2 * (T : ℝ)))

theorem equalGain_bounds {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    0 < equalGain ε T ∧ equalGain ε T < 1 := by
  have hlt := Real.tanh_lt_one (ε / (2 * (T : ℝ)))
  have hlow := Real.neg_one_lt_tanh (ε / (2 * (T : ℝ)))
  change 0 < Real.tanh (ε / (2 * (T : ℝ))) ∧ _
  refine ⟨?_, hlt⟩
  apply (Real.artanh_lt_artanh_iff (by norm_num) ⟨hlow, hlt⟩).mp
  rw [Real.artanh_zero, Real.artanh_tanh]
  positivity

theorem min_gain_le_equalGain {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) {μ : Fin T → ℝ}
    (hμ : ∀ t, 0 < μ t ∧ μ t < 1) (hBudget : (∑ t, 2 * Real.artanh (μ t)) ≤ ε) :
    ∃ t, μ t ≤ equalGain ε T := by
  classical
  by_contra! h
  have he := equalGain_bounds hε hT
  have hArt (t : Fin T) : Real.artanh (equalGain ε T) < Real.artanh (μ t) :=
    Real.artanh_lt_artanh (by linarith [he.1]) (hμ t).2 (h t)
  have hs : (∑ _ : Fin T, 2 * Real.artanh (equalGain ε T)) < ∑ t, 2 * Real.artanh (μ t) := by
    apply Finset.sum_lt_sum
    · intro t _
      linarith [hArt t]
    · exact ⟨⟨0, hT⟩, Finset.mem_univ _, by linarith [hArt ⟨0, hT⟩]⟩
  have hc : (∑ _ : Fin T, 2 * Real.artanh (equalGain ε T)) = ε := by
    have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
    simp [equalGain, Real.artanh_tanh]
    field_simp
  rw [hc] at hs
  linarith

noncomputable def equalGainMask {ε : ℝ} {T : ℕ} (hε : 0 < ε) (hT : 0 < T) : MaskLaw T :=
  productMask (fun _ => equalGain ε T)
    (fun _ => ⟨(equalGain_bounds hε hT).1.le, (equalGain_bounds hε hT).2.le⟩)

theorem equalGainMask_calibrated {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    Calibrated (equalGainMask hε hT).channel (fun _ => equalGain ε T) :=
  productMask_calibrated _ _ (fun _ => (equalGain_bounds hε hT).1)

theorem equalGainMask_exact_private {ε : ℝ} (hε : 0 < ε) (hT : 0 < T) :
    PureLDP (equalGainMask hε hT).channel ε ∧ D (equalGainMask hε hT).channel n = 0 := by
  have hi : IndependentResponse (equalGainMask hε hT).channel (fun _ => equalGain ε T) :=
    productMask_independentResponse _ _
  refine ⟨(hi.pureLDP_iff ε (fun _ => equalGain_bounds hε hT)).mpr ?_,
    D_eq_zero_of_independentResponse hi⟩
  have hT' : (T : ℝ) ≠ 0 := by exact_mod_cast hT.ne'
  apply le_of_eq
  simp [equalGain, Real.artanh_tanh]
  field_simp

end Paper
