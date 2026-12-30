import Paper.PredictableMoments
import Paper.TotalVariation

set_option autoImplicit false

namespace Paper

variable {T : ℕ} {α β : Type*} [Fintype α] [Fintype β]

noncomputable def fiberSignal (obs : α → β) (p f : α → ℝ) (z : β) : ℝ :=
  pushMass obs (fun x => p x * f x) z / pushMass obs p z

omit [Fintype β] in
private theorem pushMass_weighted_zero (obs : α → β) (p f : α → ℝ) (z : β)
    (hp : ∀ x, 0 ≤ p x) (hz : pushMass obs p z = 0) :
    pushMass obs (fun x => p x * f x) z = 0 := by
  classical
  unfold pushMass at hz ⊢
  apply Finset.sum_eq_zero
  intro x hx
  by_cases h : obs x = z
  · have hh := (Finset.sum_eq_zero_iff_of_nonneg
      (fun a (_ : a ∈ (Finset.univ : Finset α)) => by split <;> simp [hp])).1 hz x hx
    simp only [h, ite_true] at hh ⊢
    rw [hh, zero_mul]
  · simp [h]

omit [Fintype β] in
theorem pushMass_mul_fiberSignal (obs : α → β) (p f : α → ℝ) (z : β)
    (hp : ∀ x, 0 ≤ p x) :
    pushMass obs p z * fiberSignal obs p f z = pushMass obs (fun x => p x * f x) z := by
  by_cases hz : pushMass obs p z = 0
  · rw [hz, zero_mul, pushMass_weighted_zero obs p f z hp hz]
  · unfold fiberSignal
    exact mul_div_cancel₀ _ hz

theorem TV_reweighted_pushMass_le (obs : α → β) (p f g : α → ℝ)
    (hp : ∀ x, 0 ≤ p x) (hm : ∑ x, p x = 1) :
    TV (pushMass obs (fun x => p x * f x)) (pushMass obs (fun x => p x * g x)) ≤
      Real.sqrt (∑ z, pushMass obs p z * (fiberSignal obs p (fun x => f x - g x) z) ^ 2) / 2 := by
  classical
  have hnon (z : β) : 0 ≤ pushMass obs p z :=
    Finset.sum_nonneg fun x _ => by split <;> simp [hp]
  have hmass : ∑ z, pushMass obs p z = 1 := by
    unfold pushMass
    rw [Finset.sum_comm]
    simpa only [Finset.sum_ite_eq, Finset.mem_univ, ite_true] using hm
  apply TV_le_half_sqrt_secondMoment hnon hmass
  intro z
  rw [pushMass_mul_fiberSignal obs p _ z hp]
  unfold pushMass
  rw [← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro x _
  by_cases hz : obs x = z <;> simp [hz, mul_sub]

theorem predictablePolynomial_second_moment {A : Fin T → Type*} [∀ t, Fintype (A t)]
    [∀ t, Inhabited (A t)]
    (p : (t : Fin T) → A t → ℝ) (s : Fin T → ((t : Fin T) → A t) → ℝ)
    (f : (t : Fin T) → A t → ℝ)
    (hs : ∀ t w, (s t w) ^ 2 = 1) (hp : ∀ t, ∑ a, p t a = 1)
    (hpred : Predictable s) (hmean : ∀ t, ∑ a, p t a * f t a = 0)
    (d : Finset (Fin T) → ℝ) :
    (∑ w, independentWeight p w * (∑ I, d I * predictableMonomial s f I w) ^ 2) =
      ∑ I, (d I) ^ 2 * ∏ t ∈ I, ∑ a, p t a * (f t a) ^ 2 := by
  classical
  let M := predictableMonomial s f
  let L := independentWeight p
  have hcross (I J : Finset (Fin T)) :
      ∑ w, L w * (M I w * M J w) =
        if I = J then ∏ t ∈ I, ∑ a, p t a * (f t a) ^ 2 else 0 := by
    by_cases he : I = J
    · subst J
      simpa only [ite_true, pow_two] using predictableMonomial_second_moment p s f hs hp I
    · simpa only [he, ite_false] using predictableMonomial_cross_moment_zero p s f hs hpred hmean he
  change (∑ w, L w * (∑ I, d I * M I w) ^ 2) = _
  calc
    _ = ∑ w, ∑ (IJ : Finset (Fin T) × Finset (Fin T)),
        (d IJ.1 * d IJ.2) * (L w * (M IJ.1 w * M IJ.2 w)) := by
      apply Finset.sum_congr rfl
      intro w _
      simp only [Fintype.sum_prod_type, pow_two, Finset.sum_mul, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro I _
      apply Finset.sum_congr rfl
      intro J _
      ring
    _ = _ := by
      rw [Finset.sum_comm]
      simp only [← Finset.mul_sum, hcross, Fintype.sum_prod_type, mul_ite, mul_zero,
        Finset.sum_ite_eq, Finset.mem_univ, ite_true, pow_two]

end Paper