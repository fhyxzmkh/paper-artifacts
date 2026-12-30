import Paper.Hypercontractivity
import Paper.CubeTail
import Paper.FairMixture
import Mathlib.Analysis.SpecialFunctions.Log.Basic

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T h : ℕ}

noncomputable def extensionRadius (α : ℝ) : ℝ := Real.sqrt (8 * Real.log (24 / α))

noncomputable def extensionConstant (α : ℝ) : ℝ := α / (8 * extensionRadius α)

noncomputable def extensionGain (T h : ℕ) (α : ℝ) : ℝ :=
  extensionConstant α / Real.sqrt ((T : ℝ) * h)

noncomputable def flatProductDensity (μ : ℝ) (u : Row T) : ℝ :=
  ∏ t, (1 + μ * sign (u t))

theorem flatProductDensity_eq_productMask (μ : ℝ) (hμ : 0 ≤ μ ∧ μ ≤ 1) (u : Row T) :
    flatProductDensity μ u = (productMask (fun _ : Fin T => μ) (fun _ => hμ)).density u :=
  (productMask_density _ _ _).symm

private theorem uniformMean_mono_pointwise {f g : Row T → ℝ} (hfg : ∀ y, f y ≤ g y) :
    uniformMean f ≤ uniformMean g :=
  div_le_div_of_nonneg_right (Finset.sum_le_sum (fun y _ => hfg y)) (Nat.cast_nonneg _)

@[simp] private theorem uniformMean_one : uniformMean (fun _ : Row T => 1) = 1 := by
  simp [uniformMean]

private theorem abs_uniformMean_le (f : Row T → ℝ) :
    |uniformMean f| ≤ uniformMean (fun y => |f y|) := by
  unfold uniformMean
  rw [abs_div, abs_of_nonneg (show 0 ≤ (Fintype.card (Row T) : ℝ) from Nat.cast_nonneg _)]
  exact div_le_div_of_nonneg_right (Finset.abs_sum_le_sum_abs _ _) (Nat.cast_nonneg _)

private theorem extensionRadius_ge_one {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    1 ≤ extensionRadius α := by
  have he := Real.abs_exp_sub_one_le (x := 1 / 8) (by norm_num)
  rw [abs_le] at he
  have hlog : (1 / 8 : ℝ) ≤ Real.log (24 / α) := by
    apply (Real.le_log_iff_exp_le (by positivity)).2
    have hd : (24 : ℝ) ≤ 24 / α := by
      apply (le_div_iff₀ hα₀).2
      linarith
    exact (show Real.exp (1 / 8) ≤ 24 by linarith [he.2]).trans hd
  unfold extensionRadius
  calc
    (1 : ℝ) = Real.sqrt 1 := Real.sqrt_one.symm
    _ ≤ _ := Real.sqrt_le_sqrt (by linarith)

private theorem extensionRadius_sq {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    (extensionRadius α)^2 = 8 * Real.log (24 / α) := by
  have hlog : 0 ≤ Real.log (24 / α) := Real.log_nonneg
    ((le_div_iff₀ hα₀).2 (by linarith))
  exact Real.sq_sqrt (mul_nonneg (by norm_num) hlog)

theorem extension_gain_bounds (hT : 0 < T) (hh : 0 < h) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    0 < extensionConstant α ∧ extensionConstant α ≤ 1 / 8 ∧
      0 < extensionGain T h α ∧ extensionGain T h α ≤ 1 / 8 ∧
        (T : ℝ) * (extensionGain T h α)^2 ≤ (extensionConstant α)^2 := by
  have hA : 1 ≤ extensionRadius α := extensionRadius_ge_one hα₀ hα₁
  have hA₀ : 0 < extensionRadius α := by linarith
  have hT' : 1 ≤ (T : ℝ) := by exact_mod_cast hT
  have hh' : 1 ≤ (h : ℝ) := by exact_mod_cast hh
  have hD : 1 ≤ Real.sqrt ((T : ℝ) * h) := by
    rw [← Real.sqrt_one]
    exact Real.sqrt_le_sqrt (one_le_mul_of_one_le_of_one_le hT' hh')
  have hD₀ : 0 < Real.sqrt ((T : ℝ) * h) := by linarith
  have hc : 0 < extensionConstant α := by unfold extensionConstant; positivity
  have hc₁ : extensionConstant α ≤ 1 / 8 := by
    unfold extensionConstant
    apply (div_le_iff₀ (by positivity)).2
    linarith
  have hμ : 0 < extensionGain T h α := div_pos hc hD₀
  have hμc : extensionGain T h α ≤ extensionConstant α := div_le_self hc.le hD
  have hμ₂ : (T : ℝ) * (extensionGain T h α)^2 = (extensionConstant α)^2 / h := by
    unfold extensionGain
    rw [div_pow, Real.sq_sqrt (by positivity)]
    have hT₀ : (T : ℝ) ≠ 0 := by positivity
    field_simp
  exact ⟨hc, hc₁, hμ, hμc.trans hc₁, hμ₂.le.trans (div_le_self (sq_nonneg _) hh')⟩

private theorem log_one_add_quadratic (x : ℝ) (hx : |x| ≤ 1 / 2) :
    |Real.log (1 + x) - x| ≤ 2 * x^2 := by
  have hx₀ : 0 < 1 + x := by linarith [(abs_le.mp hx).1]
  have hu : Real.log (1 + x) ≤ x := by linarith [Real.log_le_sub_one_of_pos hx₀]
  have hl := Real.log_le_sub_one_of_pos (inv_pos.mpr hx₀)
  rw [Real.log_inv] at hl
  rw [abs_of_nonpos (sub_nonpos.mpr hu)]
  have hp : 0 ≤ 1 + 2*x := by linarith [(abs_le.mp hx).1]
  calc
    _ ≤ x - (1 - (1 + x)⁻¹) := by linarith
    _ = x^2 / (1 + x) := by field_simp; ring
    _ ≤ _ := (div_le_iff₀ hx₀).2 (by nlinarith [mul_nonneg (sq_nonneg x) hp])

private theorem flatProductDensity_pos {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ < 1) (u : Row T) :
    0 < flatProductDensity μ u := by
  apply Finset.prod_pos
  intro t _
  cases u t <;> simp [sign] <;> linarith

theorem flatProductDensity_log_bound {μ : ℝ} (hμ₀ : 0 ≤ μ) (hμ₁ : μ ≤ 1 / 2) (u : Row T) :
    |Real.log (flatProductDensity μ u) - μ * (∑ t, sign (u t))| ≤ 2 * T * μ^2 := by
  have hp (t : Fin T) : 1 + μ * sign (u t) ≠ 0 := by cases u t <;> simp [sign] <;> linarith
  unfold flatProductDensity
  rw [Real.log_prod (fun t _ => hp t), Finset.mul_sum, ← Finset.sum_sub_distrib]
  calc
    _ ≤ ∑ t, |Real.log (1 + μ * sign (u t)) - μ * sign (u t)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin T, 2 * μ^2 := by
      apply Finset.sum_le_sum
      intro t _
      have hn : |μ * sign (u t)| ≤ 1 / 2 := by
        rw [abs_mul, abs_of_nonneg hμ₀]
        cases u t <;> simpa [sign] using hμ₁
      simpa only [mul_pow, show sign (u t)^2 = 1 by cases u t <;> norm_num [sign], mul_one] using
        log_one_add_quadratic (μ * sign (u t)) hn
    _ = _ := by
      simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
      ring

theorem flatProductDensity_fourth_moment (μ : ℝ) :
    uniformMean (fun y : Row T => (flatProductDensity μ y)^4) = (1 + 6 * μ^2 + μ^4)^T := by
  have hb : (∑ b : Bool, (1 + μ * sign b)^4) = 2 * (1 + 6 * μ^2 + μ^4) := by
    simp [sign]
    ring
  simp only [uniformMean, flatProductDensity, ← Finset.prod_pow]
  rw [← Fintype.prod_sum (fun (_ : Fin T) b => (1 + μ * sign b)^4)]
  simp only [hb, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    cube_card, Nat.cast_pow, Nat.cast_ofNat, mul_pow]
  field_simp

theorem flatProductDensity_fourth_le {μ : ℝ} (hμ : |μ| ≤ 1) :
    uniformMean (fun y : Row T => (flatProductDensity μ y)^4) ≤ Real.exp (7 * T * μ^2) := by
  rw [flatProductDensity_fourth_moment]
  have hμ₂ : μ^2 ≤ 1 := by simpa using (sq_le_sq.mpr (show |μ| ≤ |(1 : ℝ)| by simpa using hμ))
  have hμ₄ : μ^4 ≤ μ^2 := by
    nlinarith [mul_nonneg (sq_nonneg μ) (sub_nonneg.mpr hμ₂)]
  have hbase : 1 + 6 * μ^2 + μ^4 ≤ Real.exp (7 * μ^2) := by
    linarith [Real.add_one_le_exp (7 * μ^2)]
  calc
    _ ≤ (Real.exp (7 * μ^2))^T := pow_le_pow_left₀ (by positivity) hbase _
    _ = _ := by rw [← Real.exp_natCast_mul]; congr 1; ring

theorem extension_central_bound (hT : 0 < T) (hh : 0 < h)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (u : Row T)
    (hu : |normalizedSignSum u| ≤ extensionRadius α * Real.sqrt h) :
    |flatProductDensity (extensionGain T h α) u - 1| ≤ α / 2 := by
  let A := extensionRadius α
  let c := extensionConstant α
  let μ := extensionGain T h α
  obtain ⟨hc₀, hc₁, hμ₀, hμ₁, hμ₂⟩ := extension_gain_bounds hT hh hα₀ hα₁
  have hA : 1 ≤ A := extensionRadius_ge_one hα₀ hα₁
  have hA₀ : 0 < A := by linarith
  have hT' : 0 < (T : ℝ) := by exact_mod_cast hT
  have hh' : 0 < (h : ℝ) := by exact_mod_cast hh
  have hTs : 0 < Real.sqrt (T : ℝ) := Real.sqrt_pos.mpr hT'
  have hhs : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hh'
  have hsum : |∑ t, sign (u t)| ≤ A * Real.sqrt h * Real.sqrt T := by
    rw [normalizedSignSum, abs_div, abs_of_pos hTs] at hu
    exact (div_le_iff₀ hTs).1 hu
  have hscale : μ * (A * Real.sqrt h * Real.sqrt T) = A * c := by
    unfold μ extensionGain
    rw [Real.sqrt_mul hT'.le]
    change c / (Real.sqrt T * Real.sqrt h) * (A * Real.sqrt h * Real.sqrt T) = A * c
    field_simp
  have hac : A * c = α / 8 := by
    unfold c extensionConstant
    change A * (α / (8 * A)) = _
    field_simp
  have hca : c ≤ α / 8 := by
    calc
      c ≤ A * c := le_mul_of_one_le_left hc₀.le hA
      _ = _ := hac
  have hc₂ : 2 * c^2 ≤ α / 8 := by
    nlinarith [mul_nonneg hc₀.le (show 0 ≤ 1/8 - c by linarith)]
  have hlog := flatProductDensity_log_bound (μ := μ) hμ₀.le
    (hμ₁.trans (by norm_num)) u
  have hL : |Real.log (flatProductDensity μ u)| ≤ α / 4 := by
    calc
      _ ≤ |Real.log (flatProductDensity μ u) - μ * (∑ t, sign (u t))| +
          |μ * (∑ t, sign (u t))| := by
        simpa only [sub_add_cancel] using abs_add_le
          (Real.log (flatProductDensity μ u) - μ * (∑ t, sign (u t))) (μ * (∑ t, sign (u t)))
      _ ≤ 2 * T * μ^2 + A * c := by
        apply add_le_add hlog
        rw [abs_mul, abs_of_pos hμ₀, ← hscale]
        exact mul_le_mul_of_nonneg_left hsum hμ₀.le
      _ ≤ _ := by rw [hac]; nlinarith
  have h := Real.abs_exp_sub_one_le (x := Real.log (flatProductDensity μ u)) (hL.trans (by linarith))
  rw [Real.exp_log (flatProductDensity_pos hμ₀.le (hμ₁.trans_lt (by norm_num)) u)] at h
  linarith

private theorem fourth_abs_sub_one_le {x : ℝ} (hx : 0 ≤ x) : |x - 1|^4 ≤ x^4 + 1 := by
  by_cases h : x ≤ 1
  · rw [abs_of_nonpos (sub_nonpos.mpr h)]
    have hu : -(x - 1) ≤ 1 := by linarith
    have hv := pow_le_pow_left₀ (neg_nonneg.mpr (sub_nonpos.mpr h)) hu 4
    nlinarith [pow_nonneg hx 4]
  · rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge h))]
    have hv := pow_le_pow_left₀ (sub_nonneg.mpr (le_of_not_ge h)) (show x - 1 ≤ x by linarith) 4
    linarith

theorem extension_deviation_fourth_le (hT : 0 < T) (hh : 0 < h)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    uniformMean (fun y : Row T => |flatProductDensity (extensionGain T h α) y - 1|^4) ≤ 8 := by
  let μ := extensionGain T h α
  let c := extensionConstant α
  obtain ⟨hc₀, hc₁, hμ₀, hμ₁, hμ₂⟩ := extension_gain_bounds hT hh hα₀ hα₁
  have hF : uniformMean (fun y : Row T => (flatProductDensity μ y)^4) ≤
      Real.exp (7 * T * μ^2) :=
    flatProductDensity_fourth_le (by rw [abs_of_pos hμ₀]; exact hμ₁.trans (by norm_num))
  have hx₀ : 0 ≤ 7 * T * μ^2 := by positivity
  have hx₁ : 7 * T * μ^2 ≤ 1 / 2 := by
    have hcc : c^2 ≤ (1 / 8 : ℝ)^2 := pow_le_pow_left₀ hc₀.le hc₁ _
    nlinarith [hμ₂.trans hcc]
  have he := Real.abs_exp_sub_one_le (x := 7*T*μ^2) (by
    rw [abs_of_nonneg hx₀]
    linarith)
  rw [abs_of_nonneg hx₀, abs_le] at he
  calc
    _ ≤ uniformMean (fun y : Row T => (flatProductDensity μ y)^4 + 1) :=
      uniformMean_mono_pointwise fun y =>
        fourth_abs_sub_one_le (flatProductDensity_pos hμ₀.le (hμ₁.trans_lt (by norm_num)) y).le
    _ = uniformMean (fun y : Row T => (flatProductDensity μ y)^4) + 1 := by
      rw [uniformMean_add, uniformMean_one]
    _ ≤ _ := by linarith [he.2]

noncomputable def extensionTail (h : ℕ) (α : ℝ) (y : Row T) : ℝ :=
  if extensionRadius α * Real.sqrt h ≤ |normalizedSignSum y| then 1 else 0

theorem extension_tail_mass (hT : 0 < T) {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) :
    uniformMean (extensionTail (T := T) h α) ≤ 2 * ((α / 24)^h)^4 := by
  let a := extensionRadius α * Real.sqrt h
  have ha : 0 ≤ a := mul_nonneg (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
  apply (normalizedSignSum_abs_tail hT a ha).trans_eq
  have he : Real.exp (-(a^2 / 2)) = (Real.exp (-Real.log (24 / α)))^(h * 4) := by
    rw [← Real.exp_natCast_mul]
    congr 1
    simp only [a, mul_pow, extensionRadius_sq hα₀ hα₁, Real.sq_sqrt (Nat.cast_nonneg _),
      Nat.cast_mul, Nat.cast_ofNat]
    ring
  rw [he, Real.exp_neg, Real.exp_log (by positivity), inv_div, pow_mul]

/-- Explicit expansion estimate for the finite box of densities in Appendix B.1. -/
theorem explicit_expansion_inequality (hT : 0 < T) (hh : 0 < h)
    {α : ℝ} (hα₀ : 0 < α) (hα₁ : α ≤ 1) (B : Row T → ℝ) (hB : HasWalshDegree B h) :
    |uniformMean (fun y => (flatProductDensity (extensionGain T h α) y - 1) * B y)| ≤
      α * uniformMean (fun y => |B y|) := by
  let F := flatProductDensity (T := T) (extensionGain T h α)
  let a := extensionRadius α * Real.sqrt h
  let e := (α / 24)^h
  let G : Row T → ℝ := fun y => if a ≤ |normalizedSignSum y| then (F y - 1)^2 else 0
  let L : Row T → ℝ := fun y => if a ≤ |normalizedSignSum y| then |F y - 1| * |B y| else 0
  have hG₀ : 0 ≤ uniformMean G := uniformMean_nonneg fun y => by unfold G; split <;> positivity
  have hL₀ : 0 ≤ uniformMean L := uniformMean_nonneg fun y => by unfold L; split <;> positivity
  have hI₀ : 0 ≤ uniformMean (extensionTail (T := T) h α) :=
    uniformMean_nonneg fun y => by unfold extensionTail; split <;> positivity
  have he₀ : 0 ≤ e := by unfold e; positivity
  have hG : uniformMean G ≤ 4 * e^2 := by
    apply (sq_le_sq₀ hG₀ (by positivity)).mp
    calc
      _ ≤ uniformMean (fun y : Row T => |F y - 1|^4) *
          uniformMean (extensionTail (T := T) h α) := by
        apply uniformMean_cs (fun _ => by positivity)
          (fun y => by unfold extensionTail; split <;> positivity)
        intro y
        dsimp only [G, extensionTail, a]
        split_ifs
        · rw [mul_one]
          exact le_of_eq (by rw [← sq_abs (F y - 1)]; ring)
        · simp
      _ ≤ 8 * (2 * e^4) := mul_le_mul (extension_deviation_fourth_le hT hh hα₀ hα₁)
        (extension_tail_mass hT hα₀ hα₁) hI₀ (by norm_num)
      _ = _ := by ring
  have hB₀ : 0 ≤ uniformMean (fun y => (B y)^2) := uniformMean_nonneg fun _ => sq_nonneg _
  have hBabs : 0 ≤ uniformMean (fun y => |B y|) := uniformMean_nonneg fun _ => abs_nonneg _
  have hL : uniformMean L ≤ 2 * e * Real.sqrt (uniformMean (fun y => (B y)^2)) := by
    apply (sq_le_sq₀ hL₀ (by positivity)).mp
    calc
      _ ≤ uniformMean (fun y => (B y)^2) * uniformMean G := by
        apply uniformMean_cs (fun _ => sq_nonneg _) (fun y => by unfold G; split <;> positivity)
        intro y
        dsimp only [L, G]
        split_ifs
        · exact le_of_eq (by rw [mul_pow, sq_abs, sq_abs]; ring)
        · simp
      _ ≤ uniformMean (fun y => (B y)^2) * (4 * e^2) := mul_le_mul_of_nonneg_left hG hB₀
      _ = _ := by rw [mul_pow, Real.sq_sqrt hB₀]; ring
  have heα : (3 : ℝ)^h * e ≤ α / 8 := by
    unfold e
    rw [← mul_pow, show (3 : ℝ) * (α / 24) = α / 8 by ring]
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hh
    rw [hk, pow_add, pow_one]
    exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) (by linarith))
  have hL' : uniformMean L ≤ (α / 2) * uniformMean (fun y => |B y|) := by
    calc
      _ ≤ 2 * e * ((3 : ℝ)^h * uniformMean (fun y => |B y|)) :=
        hL.trans (mul_le_mul_of_nonneg_left (walsh_l2_le_l1 B h hB) (by positivity))
      _ = (2 * ((3 : ℝ)^h * e)) * uniformMean (fun y => |B y|) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by linarith) hBabs
  calc
    _ ≤ uniformMean (fun y => |F y - 1| * |B y|) := by
      simpa only [abs_mul] using abs_uniformMean_le (fun y => (F y - 1) * B y)
    _ ≤ uniformMean (fun y => (α / 2) * |B y| + L y) := by
      apply uniformMean_mono_pointwise
      intro y
      unfold L
      split
      · exact le_add_of_nonneg_left (mul_nonneg (by positivity) (abs_nonneg _))
      · rename_i hy
        rw [add_zero]
        exact mul_le_mul_of_nonneg_right (extension_central_bound hT hh hα₀ hα₁ y
          (le_of_not_ge hy)) (abs_nonneg _)
    _ ≤ _ := by
      rw [uniformMean_add, uniformMean_const_mul]
      linarith

end Paper
