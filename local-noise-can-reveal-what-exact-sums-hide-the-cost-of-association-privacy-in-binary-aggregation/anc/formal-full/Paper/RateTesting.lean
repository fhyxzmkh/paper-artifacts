import Paper.RateTestingTV
import Paper.IrregularScore

set_option autoImplicit false

open Set

namespace Paper

variable {n T : ℕ}

theorem sum_pushMass_expectation {α β : Type*} [Fintype α] [Fintype β]
    (f : α → β) (p : α → ℝ) (g : β → ℝ) :
    ∑ b, pushMass f p b * g b = ∑ a, p a * g (f a) := by
  classical
  unfold pushMass
  simp only [Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl (fun a _ => by simp [ite_mul])

theorem pushMass_nonneg_of_nonneg {α β : Type*} [Fintype α]
    (f : α → β) (p : α → ℝ) (hp : ∀ x, 0 ≤ p x) (b : β) : 0 ≤ pushMass f p b := by
  classical
  unfold pushMass
  exact Finset.sum_nonneg (fun a _ => by split <;> simp [hp a])

noncomputable def tiltedRelease (Q : Channel T) (n : ℕ) (t : Fin T) (θ : ℝ) :
    Counts n T → ℝ := pushMass counts (fun y : Matrix n T => ∏ j, tiltedOutputMass Q t θ (y j))

theorem tiltedRelease_eq_input_mixture (Q : Channel T) (n : ℕ) (t : Fin T) (θ : ℝ) (k : Counts n T) :
    tiltedRelease Q n t θ k =
      ∑ x : Matrix n T, (∏ j, tiltedInputMass t θ (x j)) * releaseMass Q x k :=
  tilted_aggregate_law Q n t θ k

private theorem tiltedRelease_nonneg (Q : Channel T) (t : Fin T) {θ : ℝ}
    (hθ : θ ∈ Icc (-1 : ℝ) 1) (k : Counts n T) : 0 ≤ tiltedRelease Q n t θ k := by
  exact pushMass_nonneg_of_nonneg counts _ (fun y =>
    Finset.prod_nonneg (fun j _ => tiltedOutputMass_nonneg Q t hθ (y j))) k

private theorem tiltedRelease_sum (Q : Channel T) (t : Fin T) (θ : ℝ) :
    ∑ k : Counts n T, tiltedRelease Q n t θ k = 1 := by
  unfold tiltedRelease
  simpa only [mul_one, ← Fintype.prod_sum, tiltedOutputMass_sum, Finset.prod_const_one] using
    sum_pushMass_expectation (counts (n := n) (T := T))
      (fun y : Matrix n T => ∏ j, tiltedOutputMass Q t θ (y j)) (fun _ => 1)

/-- A two-point test on a function of the released counts gives an empirical risk bound. -/
theorem twoPoint_released_worstLoss_lower {A : Type*} [Fintype A] (Q : Channel T) (t : Fin T)
    (hn : 0 < n) {b : ℝ} (hb : b ∈ Icc (-1 : ℝ) 1) (F : Counts n T → A)
    (r : A → ℝ) (d : JointDecoder n T) (hdec : ∀ k, d t k = r (F k)) :
    (b^2 * (1 - TV (pushMass F (tiltedRelease Q n t b)) (pushMass F (tiltedRelease Q n t (-b))))) / 8 -
      1 / (4 * (n : ℝ)) ≤ worstLoss Q d := by
  let p := pushMass F (tiltedRelease Q n t b)
  let q := pushMass F (tiltedRelease Q n t (-b))
  let e (z : A) := 2 * r z - 1
  have hb' : -b ∈ Icc (-1 : ℝ) 1 := ⟨by linarith [hb.2], by linarith [hb.1]⟩
  have hm (θ : ℝ) : ∑ a, pushMass F (tiltedRelease Q n t θ) a = 1 := by
    simpa only [mul_one, tiltedRelease_sum] using
      sum_pushMass_expectation F (tiltedRelease Q n t θ) (fun _ => 1)
  have hend (θ : ℝ) (hθ : θ ∈ Icc (-1 : ℝ) 1) :
      ∑ a, pushMass F (tiltedRelease Q n t θ) a * (e a - θ)^2 ≤
        8 * worstLoss Q d + 2 / (n : ℝ) := by
    rw [sum_pushMass_expectation]
    simp only [tiltedRelease, sum_pushMass_expectation, e, ← hdec]
    have h := reportTarget_loss_bound Q t hθ (by norm_num : (0 : ℝ) < 1) hn d
    norm_num [reportProductMass] at h
    exact h
  have h := twoPoint_squaredRisk_lower p q e b (-b)
    (pushMass_nonneg_of_nonneg F _ (tiltedRelease_nonneg Q t hb))
    (pushMass_nonneg_of_nonneg F _ (tiltedRelease_nonneg Q t hb'))
    (hm b) (hm (-b))
  rw [show (b - -b)^2 / 4 = b^2 by ring] at h
  have hh := h.trans (div_le_div_of_nonneg_right (add_le_add (hend b hb) (hend (-b) hb'))
    (by norm_num : (0 : ℝ) ≤ 2))
  have hn₀ : (n : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
  have hnum : (2 : ℝ) / n = 8 * (1 / (4 * (n : ℝ))) := by
    field_simp
    norm_num
  change (b^2 * (1 - TV p q)) / 8 - 1/(4*(n : ℝ)) ≤ _
  linarith only [hh, hnum]

end Paper
