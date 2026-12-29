import ProductHeat
import Hessian
open Matrix MeasureTheory Real
namespace Polar
noncomputable section
variable {n : ℕ}
local notation "V" => (Fin (n+1) → ℝ)

/-- For one Gaussian entry G=z_i/sqrt(p), differentiate F in z_i.
The two terms are the diagonal product and the squared entry. -/
theorem entry_parts (i : Fin (n+1)) {F A B : V → ℝ} {M N p : ℝ}
    (hp : 0 < p) (cf : Continuous F) (ca : Continuous A) (cb : Continuous B)
    (bf : ∀ z, ‖F z‖ ≤ M) (ba : ∀ z, ‖A z‖ ≤ N) (bb : ∀ z, ‖B z‖ ≤ N)
    (der : ∀ y x, HasDerivAt (fun u => F (slot i y u))
      ((A (slot i y x)*B (slot i y x)-F (slot i y x)^2)/√p) x) :
    p * (∫ z : V, (z i / √p)*F z ∂normals (n+1)) =
      (∫ z, A z * B z ∂normals (n+1)) - (∫ z, F z^2 ∂normals (n+1)) := by
  have hm : 0 ≤ M := (norm_nonneg _).trans (bf 0)
  have hn : 0 ≤ N := (norm_nonneg _).trans (ba 0)
  have prod (z) : ‖A z * B z‖ ≤ N*N := by
    rw [norm_mul]
    exact mul_le_mul (ba z) (bb z) (norm_nonneg _) hn
  have sqr (z) : ‖F z ^ 2‖ ≤ M*M := by
    rw [sq,norm_mul]
    exact mul_le_mul (bf z) (bf z) (norm_nonneg _) hm
  have h := product_stein i (g:=F) (h:=fun z => (A z * B z - F z ^ 2)/√p)
    (N:=(N*N+M*M)/√p) cf (by fun_prop) bf (fun z => by
      rw [norm_div,Real.norm_of_nonneg (sqrt_nonneg _)]
      exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
        (add_le_add (prod z) (sqr z))) (sqrt_nonneg _)) der
  have ip : Integrable (fun z => A z * B z) (normals (n+1)) :=
    (integrable_const _).mono' (ca.mul cb).aestronglyMeasurable (ae_of_all _ prod)
  have isq : Integrable (fun z => F z^2) (normals (n+1)) :=
    (integrable_const _).mono' (cf.pow 2).aestronglyMeasurable (ae_of_all _ sqr)
  rw [integral_div,integral_sub ip isq] at h
  simp_rw [div_mul_eq_mul_div,integral_div,h]
  rw [div_div, ← sq, Real.sq_sqrt hp.le]
  field_simp

variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

theorem entry_direction (H B F : Mat) (i j : I) (a : ℝ) :
    (H * single i j a * B - F * (single i j a)ᵀ * F) i j =
      a * (H i i * B j j - F i j ^ 2) := by
  simp [Matrix.mul_apply,Matrix.single_apply,ite_and,sq]
  ring

theorem resolvent_entry_deriv {X B A : ℝ → Mat} {V₀ : Mat} {t a : ℝ} {i j : I}
    (hX : DMat X (single i j a) t) (hB : DMat B V₀ t)
    (hA : DMat A ((single i j a)ᵀ * X t + (X t)ᵀ * single i j a) t)
    (hr : ∀ s, A s * B s = 1) (hl : B t * A t = 1) :
    HasDerivAt (fun s => (X s * B s) i j)
      (a * ((1-X t*B t*(X t)ᵀ) i i * B t j j - (X t*B t) i j ^ 2)) t := by
  rw [← entry_direction]
  exact polar_resolvent_deriv hX hB (inverse_deriv hA hB hr hl) i j

/-- The inverse equation already controls the Frobenius correction. -/
theorem column_bound {X B : Mat} {t : ℝ} (ht : 0 < t)
    (inv : (t^2 • (1:Mat) + Xᵀ * X) * B = 1) (sym : Bᵀ = B) (j : I) :
    (∑ i, ((X*B) i j)^2) ≤ 1 / (4*t^2) := by
  have eq : Xᵀ * X * B = 1 - t^2 • B := by
    rw [add_mul,smul_mul_assoc,Matrix.one_mul,add_comm] at inv
    exact eq_sub_of_add_eq inv
  have h : (X*B)ᵀ*(X*B) = B - t^2 • (Bᵀ*B) := by
    rw [transpose_mul,sym,← Matrix.mul_assoc,Matrix.mul_assoc B Xᵀ X,
        Matrix.mul_assoc,eq,mul_sub,Matrix.mul_one,Matrix.mul_smul]
  have hd := congrArg (fun A : Mat => A j j) h
  simp only [Matrix.mul_apply,transpose_apply,Matrix.sub_apply,Matrix.smul_apply,
    smul_eq_mul,← sq] at hd
  have hg := Finset.single_le_sum (f:=fun i => (B i j)^2)
    (fun i _ => sq_nonneg _) (Finset.mem_univ j)
  simp only [Matrix.mul_apply]
  rw [hd,le_div_iff₀ (by positivity)]
  nlinarith only [sq_nonneg (2*t^2*B j j-1),
    mul_le_mul_of_nonneg_left hg (sq_nonneg (t^2))]

theorem correction_bound {X B : Mat} {t : ℝ} (ht : 0 < t)
    (inv : (t^2 • (1:Mat) + Xᵀ * X) * B = 1) (sym : Bᵀ = B) :
    (∑ i, ∑ j, ((X*B) i j)^2) ≤ (Fintype.card I:ℝ) / (4*t^2) := by
  rw [Finset.sum_comm]
  simpa [div_eq_mul_inv] using Finset.sum_le_sum
    (s:=Finset.univ) (fun j _ => column_bound ht inv sym j)

theorem trace_balance {X B : Mat} {t : ℝ}
    (inv : (t^2 • (1:Mat) + Xᵀ * X) * B = 1) :
    (∑ i, ∑ j, X i j * (X*B) i j) = (Fintype.card I:ℝ) - t^2 * B.trace := by
  have eq : Xᵀ * (X * B) = 1 - t^2 • B := by
    rw [add_mul,smul_mul_assoc,Matrix.one_mul,add_comm,Matrix.mul_assoc] at inv
    exact eq_sub_of_add_eq inv
  rw [Finset.sum_comm]
  have h := congrArg Matrix.trace eq
  rw [trace_sub,trace_smul,trace_one] at h
  simpa [Matrix.trace,Matrix.mul_apply] using h

end
end Polar

#print axioms Polar.entry_parts
#print axioms Polar.entry_direction
#print axioms Polar.resolvent_entry_deriv
#print axioms Polar.column_bound
#print axioms Polar.correction_bound
#print axioms Polar.trace_balance
