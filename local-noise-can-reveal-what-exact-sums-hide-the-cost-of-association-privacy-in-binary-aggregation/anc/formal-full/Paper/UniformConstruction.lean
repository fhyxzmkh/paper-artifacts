import Paper.Extension
import Paper.Subcube
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T h : ℕ}

abbrev LowWalshIndex (T h : ℕ) := {I : Finset (Fin T) // I.card ≤ h}

noncomputable def lowWalshProjection (T h : ℕ) : (Row T → ℝ) →ₗ[ℝ] (LowWalshIndex T h → ℝ) where
  toFun f I := walshCoeff f I.val
  map_add' f g := by
    funext I
    change uniformMean (fun y => (f y + g y) * walshChar I.val y) =
      uniformMean (fun y => f y * walshChar I.val y) + uniformMean (fun y => g y * walshChar I.val y)
    simp only [add_mul, uniformMean_add]
  map_smul' a f := by
    funext I
    change uniformMean (fun y => (a * f y) * walshChar I.val y) =
      a * uniformMean (fun y => f y * walshChar I.val y)
    simp only [mul_assoc, uniformMean_const_mul]

/-- The low-degree projection of the box |g|≤α contains every vector satisfying
its support inequalities against all low-degree polynomials. -/
theorem exists_box_walsh_matching {α : ℝ} (hα : 0 ≤ α) (f : Row T → ℝ)
    (hf : ∀ B : Row T → ℝ, HasWalshDegree B h →
      |uniformMean (fun y => f y * B y)| ≤ α * uniformMean (fun y => |B y|)) :
    ∃ g : Row T → ℝ, (∀ y, |g y| ≤ α) ∧
      ∀ I : Finset (Fin T), I.card ≤ h → walshCoeff g I = walshCoeff f I := by
  classical
  let π := lowWalshProjection T h
  let box : Set (Row T → ℝ) := Set.Icc (fun _ => -α) (fun _ => α)
  let U : Set (LowWalshIndex T h → ℝ) := π '' box
  have hU : π f ∈ U := by
    by_contra hfU
    have hconv : Convex ℝ U := (convex_Icc _ _).linear_image π
    have hcompact : IsCompact U := isCompact_Icc.image π.continuous_of_finiteDimensional
    obtain ⟨l, b, hsep, hgt⟩ := geometric_hahn_banach_closed_point hconv hcompact.isClosed hfU
    let c : LowWalshIndex T h → ℝ := fun I => l (Pi.single I 1)
    let B : Row T → ℝ := fun y => ∑ I : LowWalshIndex T h, c I * walshChar I.val y
    have hdeg : HasWalshDegree B h := by
      intro I hI
      unfold walshCoeff rawWalsh B
      simp_rw [Finset.sum_mul]
      rw [Finset.sum_comm]
      simp_rw [mul_assoc, ← Finset.mul_sum, walshChar_orthogonal]
      have hne (J : LowWalshIndex T h) : J.val ≠ I := by
        intro he
        exact (not_le_of_gt hI) (he ▸ J.property)
      simp only [hne, ite_false, mul_zero, Finset.sum_const_zero, zero_div]
    have expand (w : LowWalshIndex T h → ℝ) :
        w = ∑ I : LowWalshIndex T h, w I • Pi.single I (1 : ℝ) := by
      funext I
      simp [Finset.sum_apply, Pi.single_apply, mul_ite]
    have evaluate (v : Row T → ℝ) : l (π v) = uniformMean (fun y => v y * B y) := by
      calc
        _ = l (∑ I : LowWalshIndex T h, (π v I) • Pi.single I (1 : ℝ)) :=
          congrArg (fun w => l w) (expand (π v))
        _ = ∑ I : LowWalshIndex T h, c I * walshCoeff v I.val := by
          simp only [map_sum, map_smul, smul_eq_mul, c]
          apply Finset.sum_congr rfl
          intro I _
          change walshCoeff v I.val * l (Pi.single I 1) = _
          ring
        _ = _ := by
          simp only [walshCoeff, rawWalsh, uniformMean, B, ← mul_div_assoc, ← Finset.sum_div,
            Finset.mul_sum]
          rw [Finset.sum_comm]
          congr 1
          apply Finset.sum_congr rfl
          intro y _
          apply Finset.sum_congr rfl
          intro I _
          ring
    let v : Row T → ℝ := fun y => if 0 ≤ B y then α else -α
    have hv : v ∈ box := by
      constructor <;> intro y <;> unfold v <;> split <;> linarith
    have hvprod (y : Row T) : v y * B y = α * |B y| := by
      unfold v
      split
      · rw [abs_of_nonneg ‹0 ≤ B y›]
      · rw [abs_of_neg (lt_of_not_ge ‹¬ 0 ≤ B y›)]
        ring
    have hstrict := (hsep (π v) ⟨v, hv, rfl⟩).trans hgt
    rw [evaluate v, evaluate f] at hstrict
    simp only [hvprod, uniformMean_const_mul] at hstrict
    exact (not_lt_of_ge ((le_abs_self _).trans (hf B hdeg))) hstrict
  obtain ⟨g, hg, he⟩ := hU
  refine ⟨g, fun y => abs_le.mpr ⟨hg.1 y, hg.2 y⟩, ?_⟩
  intro I hI
  exact congrFun he ⟨I, hI⟩

theorem productMask_moment (μ : Fin T → ℝ) (hμ : ∀ t, 0 ≤ μ t ∧ μ t ≤ 1)
    (I : Finset (Fin T)) :
    (productMask μ hμ).moment I = ∏ t ∈ I, μ t := by
  classical
  let w (t : Fin T) (b : Bool) := if b then truthProb (μ t) else 1 - truthProb (μ t)
  let f (t : Fin T) (b : Bool) := w t b * (if t ∈ I then sign b else 1)
  have hχ (u : Row T) :
      walshChar I u = ∏ t, if t ∈ I then sign (u t) else 1 := by
    rw [← Finset.prod_filter]
    simp [walshChar]
  have hb (t : Fin T) : (∑ b, f t b) = if t ∈ I then μ t else 1 := by
    by_cases ht : t ∈ I
    · simp [f, w, ht, sign, truthProb]
      ring
    · simp [f, w, ht]
  change (∑ u : Row T, (∏ t, w t (u t)) * walshChar I u) = _
  simp_rw [hχ, ← Finset.prod_mul_distrib]
  change (∑ u : Row T, ∏ t, f t (u t)) = _
  rw [← Fintype.prod_sum f]
  simp only [hb]
  rw [← Finset.prod_filter]
  simp

private theorem walshCoeff_add (f g : Row T → ℝ) (I : Finset (Fin T)) :
    walshCoeff (fun y => f y + g y) I = walshCoeff f I + walshCoeff g I := by
  change uniformMean (fun y => (f y + g y) * walshChar I y) =
    uniformMean (fun y => f y * walshChar I y) + uniformMean (fun y => g y * walshChar I y)
  simp only [add_mul, uniformMean_add]

theorem exists_uniform_moment_mask (hT : 0 < T) (hh : 0 < h) {α : ℝ}
    (hα₀ : 0 < α) (hα₁ : α < 1) :
    ∃ q : MaskLaw T, (∀ y, 1 - α ≤ q.density y ∧ q.density y ≤ 1 + α) ∧
      ∀ I : Finset (Fin T), I.card ≤ h → q.moment I = (extensionGain T h α)^I.card := by
  let μ := extensionGain T h α
  let F := flatProductDensity (T := T) μ
  obtain ⟨_, _, hμ₀, hμ₁, _⟩ := extension_gain_bounds hT hh hα₀ hα₁.le
  let prod : MaskLaw T := productMask (fun _ => μ) (fun _ => ⟨hμ₀.le, hμ₁.trans (by norm_num)⟩)
  have hF : F = prod.density := funext (flatProductDensity_eq_productMask μ _)
  obtain ⟨g, hg, hcoeff⟩ := exists_box_walsh_matching (h := h) hα₀.le (fun y => F y - 1)
    (fun B hB => explicit_expansion_inequality hT hh hα₀ hα₁.le B hB)
  have hpres (I : Finset (Fin T)) (hI : I.card ≤ h) :
      walshCoeff (fun y => 1 + g y) I = walshCoeff F I := by
    calc
      _ = walshCoeff (fun _ => 1) I + walshCoeff g I := walshCoeff_add _ _ _
      _ = walshCoeff (fun y => 1 + (F y - 1)) I := by rw [hcoeff I hI, walshCoeff_add]
      _ = _ := by
        apply congrArg (walshCoeff · I)
        funext y
        ring
  have hmass : uniformMean (fun y => 1 + g y) = 1 := by
    have he := hpres ∅ (by simp)
    change uniformMean (fun y => (1 + g y) * walshChar ∅ y) =
      uniformMean (fun y => F y * walshChar ∅ y) at he
    simpa only [walshChar_empty, mul_one, hF, prod.uniformMean_density] using he
  let C : ℝ := Fintype.card (Row T)
  have hC : 0 < C := by
    dsimp only [C]
    exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row T))
  let q : MaskLaw T :=
    { weight := fun y => (1 + g y) / C
      nonneg := fun y => div_nonneg (by linarith [(abs_le.mp (hg y)).1]) hC.le
      mass := by rw [← Finset.sum_div]; exact hmass }
  have hd (y : Row T) : q.density y = 1 + g y := by
    change C * ((1 + g y) / C) = _
    rw [← mul_div_assoc, mul_div_cancel_left₀ _ hC.ne']
  refine ⟨q, ?_, ?_⟩
  · intro y
    rw [hd]
    exact ⟨by linarith [(abs_le.mp (hg y)).1], by linarith [(abs_le.mp (hg y)).2]⟩
  · intro I hI
    rw [← q.walshCoeff_density, funext hd, hpres I hI, hF, prod.walshCoeff_density]
    unfold prod
    rw [productMask_moment, Finset.prod_const]

noncomputable def extensionBudgetFraction (ε : ℝ) : ℝ :=
  (Real.exp ε - 1) / (Real.exp ε + 1)

theorem extensionBudgetFraction_bounds {ε : ℝ} (hε : 0 < ε) :
    0 < extensionBudgetFraction ε ∧ extensionBudgetFraction ε < 1 := by
  have hR : 1 < Real.exp ε := Real.one_lt_exp_iff.mpr hε
  unfold extensionBudgetFraction
  exact ⟨div_pos (sub_pos.mpr hR) (by positivity), (div_lt_one (by positivity)).2 (by linarith)⟩

/-- Appendix B.1's h-wise independent calibrated mask, with its exact
density budget, gain and all finite low-order cylinder laws. -/
theorem exists_uniform_private_mask (hT : 0 < T) (hh : 0 < h) {ε : ℝ} (hε : 0 < ε) :
    let α := extensionBudgetFraction ε
    let μ := extensionGain T h α
    ∃ q : MaskLaw T, PureLDP q.channel ε ∧ Calibrated q.channel (fun _ => μ) ∧
      (∀ I : Finset (Fin T), I.card ≤ h → q.moment I = μ^I.card) ∧
      ∀ (I : Finset (Fin T)) (y : Row T), I.card ≤ h →
        q.cylinderMass I y = ∏ t ∈ I, (1 + μ * sign (y t)) / 2 := by
  let α := extensionBudgetFraction ε
  let μ := extensionGain T h α
  obtain ⟨hα₀, hα₁⟩ := extensionBudgetFraction_bounds hε
  obtain ⟨q, hd, hm⟩ := exists_uniform_moment_mask hT hh hα₀ hα₁
  have hR : 0 < Real.exp ε := Real.exp_pos _
  have hbudget : 1 + α = Real.exp ε * (1 - α) := by
    unfold α extensionBudgetFraction
    field_simp
    ring
  have hg (t : Fin T) : q.gain t = μ := by
    have he := hm {t} (by simpa using Nat.succ_le_of_lt hh)
    simpa [μ] using he
  refine ⟨q, ?_, ?_, hm, ?_⟩
  · apply (q.channel_pureLDP_iff ε).2
    intro y y'
    have hC : 0 < (Fintype.card (Row T) : ℝ) := by
      exact_mod_cast (Fintype.card_pos : 0 < Fintype.card (Row T))
    apply (mul_le_mul_iff_of_pos_left hC).mp
    calc
      _ = q.density y := rfl
      _ ≤ 1 + α := (hd y).2
      _ = Real.exp ε * (1 - α) := hbudget
      _ ≤ Real.exp ε * q.density y' := mul_le_mul_of_nonneg_left (hd y').1 hR.le
      _ = _ := by unfold MaskLaw.density; ring
  · apply (q.channel_calibrated_iff _).2
    intro t
    exact ⟨(extension_gain_bounds hT hh hα₀ hα₁.le).2.2.1, hg t⟩
  · intro I y hI
    calc
      _ = ∏ t ∈ I, (1 + q.gain t * sign (y t)) / 2 := by
        apply q.cylinderMass_eq_prod_of_moments
        intro J hJ
        have hJh := (Finset.card_le_card (Finset.mem_powerset.mp hJ)).trans hI
        simp only [hm J hJh, hg, Finset.prod_const, μ, α]
      _ = _ := by simp only [hg, μ, α]

end Paper
