import HighTarget
import Proxy
set_option autoImplicit false
set_option maxHeartbeats 1350000
noncomputable section
open Paper Sprint Positive Comparison
namespace Spectral
variable {T : ℕ}

def cubeSize (T : ℕ) : ℝ := Fintype.card (Row T)
def tiltInput (s : ℝ) (v : Fin T → ℝ) (x : Row T) := s * ip v (signs x) / cubeSize T
def adjust (s : ℝ) (v : Fin T → ℝ) := repairC (fun _ => 0) (tiltInput s v)

lemma linear_moment (v : Fin T → ℝ) (i : Fin T) :
    ∑ x : Row T, ip v (signs x) * sign (x i) = cubeSize T * v i := by
  simp only [ip,signs,Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,sign2,mul_ite,mul_zero,Fintype.sum_ite_eq']
  rw [cubeSize,mul_comm]

lemma linear_norm (v : Fin T → ℝ) :
    ∑ x : Row T, (ip v (signs x))^2 = cubeSize T * norm2 v := by
  have e (x : Row T) : (ip v (signs x))^2 =
      ∑ i, v i * (ip v (signs x)*sign (x i)) := by
    rw [sq]
    conv_lhs => rhs; unfold ip signs
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => by ring
  simp only [e]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum,linear_moment]
  rw [norm2,Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem adjust_bound (s : ℝ) (v : Fin T → ℝ) :
    1 ≤ adjust s v ∧ (adjust s v - 1)^2 ≤ s^2 * norm2 v := by
  have hc : 0 < cubeSize T := cardPos T
  have h := sq_sum_le_card_mul_sum_sq (s:=Finset.univ)
    (f:=fun x : Row T => |ip v (signs x)|)
  simp only [Finset.card_univ,sq_abs,linear_norm] at h
  simp only [adjust,repairC,sub_zero,add_sub_cancel_left]
  refine ⟨le_add_of_nonneg_right (by positivity),?_⟩
  simp only [tiltInput,abs_div,abs_mul,abs_of_pos hc,← Finset.sum_div,
    ← Finset.mul_sum,div_pow,mul_pow,sq_abs]
  rw [div_le_iff₀ (by positivity)]
  change _ ≤ cubeSize T * _ at h
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg s)).trans_eq (by ring)

theorem signed_path (v : Fin T → ℝ) (s : ℝ) (i : Fin T) :
    ∃ f : Path i (s*v i/adjust s v),
      (∀ x, f.a x = (1/cubeSize T + |tiltInput s v x|)/adjust s v) ∧
      (∀ x, f.u x = tiltInput s v x/adjust s v) := by
  have hc : 0 < cubeSize T := cardPos T
  have hm : ∑ _ : Row T, 1/cubeSize T = 1 := by
    rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change cubeSize T * (1/cubeSize T) = 1
    field_simp
  have ho (x : Row T) : tiltInput s v (neg x) = -tiltInput s v x := by
    simp [tiltInput,ip,signs,neg_s,Finset.sum_neg_distrib,neg_div]
  have he : (∑ x, tiltInput s v x * sign (x i)) = s*v i := by
    simp only [tiltInput,div_mul_eq_mul_div,← Finset.sum_div,mul_assoc,
      ← Finset.mul_sum,linear_moment]
    field_simp
  simpa only [sub_zero,adjust] using (repaired_path (r:=s*v i/adjust s v) (t:=i)
    (fun _ => 1/cubeSize T) (fun _ => 0) (tiltInput s v)
    hm (fun _ => rfl) (fun _ => (neg_zero : -(0:ℝ)=0).symm) ho
    (fun _ => by rw [abs_zero];positivity) (by rw [he];rfl))

#print axioms adjust_bound
#print axioms signed_path
end Spectral
