import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.SeriesBounds
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

open Filter Topology

set_option autoImplicit false

namespace Paper

private theorem tendsto_varying_one_add_div_pow_exp {m : ℕ → ℕ} {g : ℕ → ℝ} {a : ℝ}
    (hm : Tendsto m atTop atTop) (hg : Tendsto g atTop (𝓝 a)) :
    Tendsto (fun j => (1 + g j / (m j : ℝ)) ^ m j) atTop (𝓝 (Real.exp a)) := by
  have hmreal : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hFixed (x : ℝ) : Tendsto (fun j => (1 + x / (m j : ℝ)) ^ m j) atTop (𝓝 (Real.exp x)) :=
    (Real.tendsto_one_add_div_pow_exp x).comp hm
  have hNonneg (x : ℝ) : ∀ᶠ j in atTop, 0 ≤ 1 + x / (m j : ℝ) := by
    filter_upwards [hmreal.eventually (eventually_gt_atTop |x|)] with j hj
    have hjpos : 0 < (m j : ℝ) := (abs_nonneg _).trans_lt hj
    have hdiv : -1 ≤ x / (m j : ℝ) := (le_div_iff₀ hjpos).2 (by linarith [neg_abs_le x])
    linarith only [hdiv]
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between (max_lt hb (Real.exp_pos a))
    have hcpos : 0 < c := (le_max_right b 0).trans_lt hc
    let x := Real.log c
    have hxExp : Real.exp x = c := Real.exp_log hcpos
    have hx : x < a := Real.exp_lt_exp.mp (hxExp ▸ hc')
    have hbx : b < Real.exp x := hxExp.symm ▸ (le_max_left b 0).trans_lt hc
    filter_upwards [(hFixed x).eventually (lt_mem_nhds hbx), hNonneg x,
      hg.eventually (lt_mem_nhds hx)] with j hj hn hxj
    exact hj.trans_le (pow_le_pow_left₀ hn
      (add_le_add le_rfl (div_le_div_of_nonneg_right hxj.le (Nat.cast_nonneg (m j)))) _)
  · intro b hb
    obtain ⟨c, hc, hc'⟩ := exists_between hb
    let x := Real.log c
    have hxExp : Real.exp x = c := Real.exp_log ((Real.exp_pos a).trans hc)
    have hx : a < x := Real.exp_lt_exp.mp (hxExp ▸ hc)
    have hxb : Real.exp x < b := hxExp.symm ▸ hc'
    filter_upwards [(hFixed x).eventually (gt_mem_nhds hxb), hNonneg (a - 1),
      hg.eventually (gt_mem_nhds hx), hg.eventually (lt_mem_nhds (by linarith : a - 1 < a))]
      with j hj hn hxj hgj
    have hgpos := hn.trans (add_le_add le_rfl (div_le_div_of_nonneg_right hgj.le (Nat.cast_nonneg (m j))))
    exact (pow_le_pow_left₀ hgpos
      (add_le_add le_rfl (div_le_div_of_nonneg_right hxj.le (Nat.cast_nonneg (m j)))) _).trans_lt hj

/-- A cosine average for a finite row projected onto one direction. -/
noncomputable def scaledCosineAverage {α : Type*} [Fintype α] (m : ℕ) (p z : α → ℝ) : ℝ :=
  ∑ y, p y * Real.cos (z y / Real.sqrt (m : ℝ))

theorem scaledCosineAverage_fourth_error {α : Type*} [Fintype α] {m : ℕ} (hm : 0 < m)
    (p z : α → ℝ) (hp : ∀ y, 0 ≤ p y) (hpm : ∑ y, p y = 1) :
    0 ≤ (m : ℝ) * (scaledCosineAverage m p z - 1) + (∑ y, p y * z y ^ 2) / 2 ∧
      (m : ℝ) * (scaledCosineAverage m p z - 1) + (∑ y, p y * z y ^ 2) / 2 ≤
        (∑ y, p y * z y ^ 4) / (24 * (m : ℝ)) := by
  have hm' : 0 < (m : ℝ) := by exact_mod_cast hm
  have hsq := Real.sq_sqrt hm'.le
  have hfour : Real.sqrt (m : ℝ) ^ 4 = (m : ℝ) ^ 2 := by
    rw [show (4 : ℕ) = 2 * 2 by decide, pow_mul, hsq]
  have hlo (y : α) : 1 - z y ^ 2 / (2 * (m : ℝ)) ≤ Real.cos (z y / Real.sqrt (m : ℝ)) := by
    have h := Real.one_sub_sq_div_two_le_cos (x := z y / Real.sqrt (m : ℝ))
    rw [div_pow, hsq, div_div, mul_comm (m : ℝ) 2] at h
    exact h
  have hhi (y : α) :
      Real.cos (z y / Real.sqrt (m : ℝ)) ≤ 1 - z y ^ 2 / (2 * (m : ℝ)) +
        z y ^ 4 / (24 * (m : ℝ) ^ 2) := by
    have h := Real.cos_le_one_sub_sq_div_two_add_pow_four (z y / Real.sqrt (m : ℝ))
    rw [div_pow, hsq, div_div, mul_comm (m : ℝ) 2,
      div_pow, hfour, div_div, mul_comm ((m : ℝ) ^ 2) 24] at h
    exact h
  have hL := Finset.sum_le_sum (s := Finset.univ) fun y _ => mul_le_mul_of_nonneg_left (hlo y) (hp y)
  have hU := Finset.sum_le_sum (s := Finset.univ) fun y _ => mul_le_mul_of_nonneg_left (hhi y) (hp y)
  simp only [mul_sub, mul_add, mul_one, ← mul_div_assoc, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← Finset.sum_div, hpm] at hL hU
  unfold scaledCosineAverage
  have h₂ : (m : ℝ) * ((∑ y, p y * z y ^ 2) / (2 * (m : ℝ))) = (∑ y, p y * z y ^ 2) / 2 := by
    field_simp
  have h₄ : (m : ℝ) * ((∑ y, p y * z y ^ 4) / (24 * (m : ℝ) ^ 2)) =
      (∑ y, p y * z y ^ 4) / (24 * (m : ℝ)) := by
    field_simp
  have h1 := mul_le_mul_of_nonneg_left hL hm'.le
  have h2 := mul_le_mul_of_nonneg_left hU hm'.le
  simp only [mul_add, mul_sub, mul_one, h₂, h₄] at h1 h2
  constructor <;> linarith only [h1, h2]

/-- Scalar convergence of powers of the characteristic factor for a symmetric triangular row law.
The observation space and row law may vary along the sequence. -/
theorem tendsto_scaledCosineAverage_pow {α : ℕ → Type*} [∀ j, Fintype (α j)]
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop)
    (p z : ∀ j, α j → ℝ) (hp : ∀ j y, 0 ≤ p j y) (hpm : ∀ j, ∑ y, p j y = 1)
    {v K : ℝ} (hV : Tendsto (fun j => ∑ y, p j y * z j y ^ 2) atTop (𝓝 v))
    (hK : ∀ j, ∑ y, p j y * z j y ^ 4 ≤ K) :
    Tendsto (fun j => scaledCosineAverage (m j) (p j) (z j) ^ m j) atTop
      (𝓝 (Real.exp (-v / 2))) := by
  let C := fun j => scaledCosineAverage (m j) (p j) (z j)
  let q := fun j => (m j : ℝ) * (C j - 1)
  let e := fun j => q j + (∑ y, p j y * z j y ^ 2) / 2
  have hmreal : Tendsto (fun j => (m j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hm
  have hmpos : ∀ᶠ j in atTop, 0 < m j := hm.eventually (eventually_gt_atTop 0)
  have hePos : ∀ᶠ j in atTop, 0 ≤ e j := hmpos.mono fun j hj =>
    (scaledCosineAverage_fourth_error hj (p j) (z j) (hp j) (hpm j)).1
  have heUpper : ∀ᶠ j in atTop, e j ≤ (K / 24) * (m j : ℝ)⁻¹ := by
    filter_upwards [hmpos] with j hj
    have hj' : 0 < (m j : ℝ) := by exact_mod_cast hj
    calc
      _ ≤ (∑ y, p j y * z j y ^ 4) / (24 * (m j : ℝ)) :=
        (scaledCosineAverage_fourth_error hj (p j) (z j) (hp j) (hpm j)).2
      _ ≤ K / (24 * (m j : ℝ)) := div_le_div_of_nonneg_right (hK j) (by positivity)
      _ = _ := by rw [div_mul_eq_div_div, div_eq_mul_inv (K / 24)]
  have heZero : Tendsto e atTop (𝓝 0) := by
    have hu : Tendsto (fun j => (K / 24) * (m j : ℝ)⁻¹) atTop (𝓝 0) := by
      have hi : Tendsto (fun j => (m j : ℝ)⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero.comp hmreal
      simpa only [mul_zero] using (tendsto_const_nhds (x := K / 24)).mul hi
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu hePos heUpper
  have hq : Tendsto q atTop (𝓝 (-v / 2)) := by
    have h := heZero.sub (hV.div_const 2)
    have heq : (fun j => e j - (∑ y, p j y * z j y ^ 2) / 2) = q := by funext j; dsimp [e]; ring
    rw [heq] at h
    simpa only [zero_sub, neg_div] using h
  apply (tendsto_varying_one_add_div_pow_exp hm hq).congr'
  filter_upwards [hmpos] with j hj
  have hj' : (m j : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hj
  dsimp [q, C]
  rw [mul_div_cancel_left₀ _ hj']
  congr 1
  ring

end Paper
