import V8Math.OrderRecursion

open MeasureTheory Set Real
set_option autoImplicit false
set_option maxHeartbeats 1200000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

/-- Number of failed uniforms encountered before the requested successes,
with observation stopped at the end of the finite array. -/
def failuresBefore (α : ℝ) : {l : ℕ} → ℕ → Reports l → ℕ
  | 0, _, _ => 0
  | _+1, 0, _ => 0
  | l+1, s+1, u =>
      if u 0 < α then failuresBefore α s (fun i : Fin l => u i.succ)
      else 1 + failuresBefore α (s+1) (fun i : Fin l => u i.succ)

theorem failuresBefore_le (α : ℝ) {l : ℕ} (s : ℕ) (u : Reports l) :
    failuresBefore α s u ≤ l := by
  induction l generalizing s with
  | zero => simp [failuresBefore]
  | succ l ih =>
    cases s with
    | zero => simp [failuresBefore]
    | succ s =>
      unfold failuresBefore
      split
      · exact (ih _ _).trans (Nat.le_succ _)
      · have h := ih (s+1) (fun i => u i.succ)
        omega

theorem failuresBefore_meas (α : ℝ) (l s : ℕ) :
    Measurable (failuresBefore α (l:=l) s) := by
  induction l generalizing s with
  | zero => simpa only [failuresBefore] using measurable_const
  | succ l ih =>
    cases s with
    | zero => simpa only [failuresBefore] using measurable_const
    | succ s =>
      have hT : Measurable (fun u : Reports (l+1) => fun i : Fin l => u i.succ) :=
        Measurable.of_eval fun _ => measurable_pi_apply _
      change Measurable (fun u : Reports (l+1) =>
        if u 0 < α then failuresBefore α s (fun i : Fin l => u i.succ)
        else 1+failuresBefore α (s+1) (fun i : Fin l => u i.succ))
      exact Measurable.ite (measurableSet_lt (measurable_pi_apply _) measurable_const)
        ((ih s).comp hT) (measurable_const.add ((ih (s+1)).comp hT))

def failureMoment (α t : ℝ) (l s : ℕ) :=
  ∫ u : Reports l, t^failuresBefore α s u ∂uniformSample l

theorem failurePower_integrable {α t : ℝ} (ht : 1 ≤ t) (l s : ℕ) :
    Integrable (fun u : Reports l => t^failuresBefore α s u) (uniformSample l) := by
  apply Integrable.of_bound ((Measurable.of_discrete : Measurable (fun j : ℕ => t^j)).comp (failuresBefore_meas α l s)).aestronglyMeasurable
    (t^l)
  exact ae_of_all _ fun u => by
    change ‖t^failuresBefore α s u‖ ≤ t^l
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)]
    exact pow_le_pow_right₀ ht (failuresBefore_le α s u)

theorem failureMoment_zero_length (α t : ℝ) (s : ℕ) : failureMoment α t 0 s = 1 := by
  simp [failureMoment,failuresBefore,probReal_univ]

theorem failureMoment_zero_success (α t : ℝ) (l : ℕ) : failureMoment α t l 0 = 1 := by
  cases l <;> simp [failureMoment,failuresBefore,probReal_univ]

theorem failureMoment_step {α t : ℝ} (hα : α ∈ Icc 0 1) (ht : 1 ≤ t) (l s : ℕ) :
    failureMoment α t (l+1) (s+1) =
      α*failureMoment α t l s+(1-α)*t*failureMoment α t l (s+1) := by
  let f := fun p : ℝ × Reports l =>
    if p.1 < α then t^failuresBefore α s p.2
    else t*(t^failuresBefore α (s+1) p.2)
  have hm : Measurable f := Measurable.ite
    (measurableSet_lt measurable_fst measurable_const)
    (((Measurable.of_discrete : Measurable (fun j : ℕ => t^j)).comp (failuresBefore_meas α l s)).comp measurable_snd)
    ((((Measurable.of_discrete : Measurable (fun j : ℕ => t^j)).comp (failuresBefore_meas α l (s+1))).comp measurable_snd).const_mul t)
  have hi : Integrable f (uniformCoin.prod (uniformSample l)) := by
    apply Integrable.of_bound hm.aestronglyMeasurable (t^(l+1))
    apply ae_of_all
    intro p
    change ‖(if p.1 < α then t^failuresBefore α s p.2
      else t*(t^failuresBefore α (s+1) p.2))‖ ≤ t^(l+1)
    split
    · rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg (zero_le_one.trans ht) _)]
      exact pow_le_pow_right₀ ht ((failuresBefore_le α s p.2).trans (Nat.le_succ _))
    · rw [Real.norm_eq_abs,abs_of_nonneg (by positivity),← pow_succ']
      exact pow_le_pow_right₀ ht (Nat.succ_le_succ (failuresBefore_le α (s+1) p.2))
  have hsub : (∫ p, f p ∂uniformCoin.prod (uniformSample l)) =
      failureMoment α t (l+1) (s+1) := by
    rw [preserved_integral (Ranks.split 0) hm]
    apply integral_congr_ae
    apply ae_of_all
    intro u
    change f (u 0,fun j : Fin l => u ((0 : Fin (l+1)).succAbove j)) =
      t^failuresBefore α (s+1) u
    simp only [f, Fin.succAbove_zero, failuresBefore]
    split <;> simp [pow_add]
  have hslice (v : ℝ) : (∫ u, f (v,u) ∂uniformSample l) =
    if v < α then failureMoment α t l s else t*failureMoment α t l (s+1) := by
    by_cases h : v < α
    · simp [f,h,failureMoment]
    · simp [f,h,failureMoment,integral_const_mul]
  rw [← hsub,integral_prod _ hi]
  simp_rw [hslice]
  rw [Ranks.coin_step hα]
  ring

theorem failureMoment_le {α t : ℝ} (hα : α ∈ Icc 0 1) (ht : 1 ≤ t)
    (hden : 0 < 1-(1-α)*t) (l s : ℕ) :
    failureMoment α t l s ≤ (α/(1-(1-α)*t))^s := by
  let a := α/(1-(1-α)*t)
  have hcoef : 0 ≤ (1-α)*t := mul_nonneg (sub_nonneg.mpr hα.2) (zero_le_one.trans ht)
  have ha : 1 ≤ a := by
    apply (le_div_iff₀ hden).2
    have hh := mul_le_mul_of_nonneg_left ht (sub_nonneg.mpr hα.2)
    linarith only [hh]
  have heq : (1-(1-α)*t)*a = α := by
    dsimp [a]
    field_simp
  change failureMoment α t l s ≤ a^s
  induction l generalizing s with
  | zero =>
    rw [failureMoment_zero_length]
    exact one_le_pow₀ ha
  | succ l ih =>
    cases s with
    | zero => rw [failureMoment_zero_success,pow_zero]
    | succ s =>
      rw [failureMoment_step hα ht]
      calc
        _ ≤ α*a^s+((1-α)*t)*a^(s+1) :=
          add_le_add (mul_le_mul_of_nonneg_left (ih s) hα.1)
            (mul_le_mul_of_nonneg_left (ih (s+1)) hcoef)
        _ = ((1-(1-α)*t)*a)*a^s+((1-α)*t)*a^(s+1) := by rw [heq]
        _ = a^(s+1) := by rw [pow_succ]; ring

end ScreenGrid
end
end V8.RealModel