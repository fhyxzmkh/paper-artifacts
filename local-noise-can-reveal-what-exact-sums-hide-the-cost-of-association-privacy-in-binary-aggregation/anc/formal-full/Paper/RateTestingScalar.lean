import Paper.RateTestingSplit
import Paper.ScalarRisk.Channel

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem pushMass_comp_eq {α β γ : Type*} [Fintype α] [Fintype β]
    (f : α → β) (g : β → γ) (p : α → ℝ) :
    pushMass g (pushMass f p) = pushMass (g ∘ f) p := by
  classical
  funext c
  have h := sum_pushMass_expectation f p (fun b => if g b = c then 1 else 0)
  simpa only [mul_ite, mul_one, mul_zero, pushMass, Function.comp_apply] using h

theorem tiltedOutputMass_target_bit (Q : Channel T) {μ : Fin T → ℝ} (hcal : Calibrated Q μ)
    (t : Fin T) (θ : ℝ) (b : Bool) :
    pushMass (fun y : Row T => y t) (tiltedOutputMass Q t θ) b =
      ScalarRisk.transition (θ*μ t) true b := by
  classical
  unfold pushMass tiltedOutputMass
  trans (∑ y : Row T, ∑ x, tiltedInputMass t θ x * (if y t = b then Q.weight x y else 0))
  · apply Finset.sum_congr rfl
    intro y _
    by_cases h : y t = b <;> simp [h]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum]
  have hc (x : Row T) : (∑ y : Row T, if y t = b then Q.weight x y else 0) =
      ScalarRisk.transition (μ t) (x t) b := ScalarRisk.rowMarginal_eq_transition hcal x t b
  simp only [hc]
  rw [← sum_pushMass_expectation (fun x : Row T => x t) (tiltedInputMass t θ)
    (fun c => ScalarRisk.transition (μ t) c b)]
  have hinput (c : Bool) :
      pushMass (fun x : Row T => x t) (tiltedInputMass t θ) c = ScalarRisk.transition θ true c :=
    by
      calc
        _ = ∑ x : Row T, if x t = c then tiltedInputMass t θ x else 0 := by
          unfold pushMass
          exact Finset.sum_congr rfl (fun x _ => by by_cases h : x t = c <;> simp [h])
        _ = _ := tiltedInputMass_sign_fiber t θ c
  simp only [hinput, ScalarRisk.transition_comp]

theorem tiltedRelease_target_count (Q : Channel T) {μ : Fin T → ℝ} (hcal : Calibrated Q μ)
    (t : Fin T) (θ : ℝ) :
    pushMass (fun k : Counts n T => k t) (tiltedRelease Q n t θ) =
      ScalarRisk.countMass (θ*μ t) (fun _ => true) := by
  classical
  let f (y : Matrix n T) : ScalarRisk.Bits n := fun j => y j t
  let w (y : Matrix n T) := ∏ j, tiltedOutputMass Q t θ (y j)
  have hbits : pushMass f w = signSampleMass n (θ*μ t) := by
    funext b
    unfold pushMass
    have he (y : Matrix n T) : (if f y = b then w y else 0) =
        ∏ j, if y j t = b j then tiltedOutputMass Q t θ (y j) else 0 := by
      by_cases hb : f y = b
      · have h (j : Fin n) : y j t = b j := congrFun hb j
        simp [hb,h,w]
      · obtain ⟨j,hj⟩ : ∃ j, y j t ≠ b j := by
          by_contra! hn
          exact hb (funext hn)
        rw [ite_eq_right hb]
        exact (Finset.prod_eq_zero (Finset.mem_univ j) (ite_eq_right hj)).symm
    trans (∑ y : Matrix n T, ∏ j, if y j t = b j then tiltedOutputMass Q t θ (y j) else 0)
    · apply Finset.sum_congr rfl
      intro y _
      by_cases hy : f y = b
      · simpa only [ite_eq_left hy] using he y
      · simpa only [ite_eq_right hy] using he y
    let wj (j : Fin n) (u : Row T) := if u t = b j then tiltedOutputMass Q t θ u else 0
    change (∑ y : Fin n → Row T, ∏ j, wj j (y j)) = _
    rw [← Fintype.prod_sum wj]
    apply Finset.prod_congr rfl
    intro j _
    calc
      _ = pushMass (fun u : Row T => u t) (tiltedOutputMass Q t θ) (b j) := by
        unfold pushMass wj
        exact Finset.sum_congr rfl (fun y _ => by by_cases h : y t = b j <;> simp [h])
      _ = _ := tiltedOutputMass_target_bit Q hcal t θ (b j)
  change pushMass (fun k : Counts n T => k t) (pushMass counts w) = _
  rw [pushMass_comp_eq]
  change pushMass (ScalarRisk.bitCount ∘ f) w = _
  rw [← pushMass_comp_eq, hbits, countMass_true_eq_pushSign]

end Paper
