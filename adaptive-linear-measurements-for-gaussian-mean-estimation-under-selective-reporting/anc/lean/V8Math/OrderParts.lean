import V8Math.OrderMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

theorem boundary {w f g : ℝ → ℝ} (hw : IntegrableOn w (Ioi 0))
    (hf : IntegrableOn f (Ioi 0)) (hg : IntegrableOn g (Ioi 0)) (hw0 : w 0 = 0)
    (hd : ∀ x, HasDerivAt w (f x-g x) x) :
    (∫ x in Ioi 0, f x) = ∫ x in Ioi 0, g x := by
  have hi : IntegrableOn (fun x => f x-g x) (Ioi 0) := hf.sub hg
  have hl := tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (fun x _ => hd x) hi hw
  have h := integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ => hd x) hi hl
  rw [integral_sub hf hg,hw0,sub_zero,sub_eq_zero] at h
  exact h

theorem moment_step (n j p : ℕ) :
    moment n j (p+1) = moment n (j+1) (p+1) +
      ((p:ℝ)+1)/((j:ℝ)+1)*moment n j p := by
  have hf := log_moment_int n j (p+1)
  have hg := (log_moment_int n j p).const_mul ((p:ℝ)+1)
  have hu := (log_moment_int n (j+1) (p+1)).const_mul ((j:ℝ)+1)
  have hi : IntegrableOn (fun y => ((p:ℝ)+1)*(y^p*logDensity n j y) +
      ((j:ℝ)+1)*(y^(p+1)*logDensity n (j+1) y)) (Ioi 0) := hg.add hu
  have hj := hf.const_mul ((j:ℝ)+1)
  have h := boundary hf hi hj (by simp) (fun y => by
    convert ((hasDerivAt_id' y).pow (p+1)).mul (log_deriv n j y) using 1
    simp only [Nat.add_sub_cancel,Nat.cast_add,Nat.cast_one,Pi.pow_apply]
    ring)
  rw [integral_add hg hu,integral_const_mul,integral_const_mul,integral_const_mul] at h
  unfold moment
  field_simp
  linarith only [h]

theorem first_step {j : ℕ} (hj : j ≤ n) :
    moment n j 1 = moment n (j+1) 1 + 1/((j:ℝ)+1) := by
  simpa [moment_zero hj] using moment_step n j 0

end Ranks

end
end V8.RealModel
