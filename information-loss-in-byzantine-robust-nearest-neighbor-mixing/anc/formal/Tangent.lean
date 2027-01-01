import Conditional
import Mathlib.Analysis.InnerProductSpace.Basic
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- A is a centrally symmetric action set, N its support function.
-- For a spectral ball, p bounds the squared Frobenius norm of each action.
theorem tangent (A : Set E) (N : E → ℝ) (p : ℝ)
    (radius : ∀ a ∈ A, ‖a‖^2 ≤ p)
    (neg : ∀ a ∈ A, -a ∈ A)
    (cap : ∀ x, ∀ a ∈ A, ⟪x,a⟫ ≤ N x)
    (attain : ∀ x, ∃ a ∈ A, ⟪x,a⟫ = N x)
    (B X : E) (K : ℝ) (unit : ‖X‖ = 1) (hk : 0 ≤ K)
    (bound : p+2*N B+‖B‖^2 ≤ K^2) : N X ≤ ⟪B,X⟫ + K := by
  obtain ⟨a,ha,e⟩ := attain X
  have h := cap B _ (neg a ha)
  rw [inner_neg_right,real_inner_comm] at h
  have b : ‖a-B‖ ≤ K := by
    have d := norm_sub_sq_real a B
    nlinarith only [d,h,radius a ha,bound,hk,norm_nonneg (a-B)]
  have c := (real_inner_le_norm (a-B) X).trans
    (show ‖a-B‖ * ‖X‖ ≤ K by rw [unit,mul_one]; exact b)
  rw [inner_sub_left,real_inner_comm X a,e] at c
  linarith

theorem affine_expectation {ι : Type} [Fintype ι] (w : ι → ℝ) (x : ι → E)
    (hw : ∀ i, 0 ≤ w i) (mass : ∑ i, w i = 1) (N : E → ℝ)
    (B : E) (K : ℝ) (b : ∀ i, N (x i) ≤ ⟪B,x i⟫ + K) :
    ∑ i, w i*N (x i) ≤ ⟪B,∑ i, w i • x i⟫ + K := by
  have h := sum_le_sum (s:=univ) (fun i _ => mul_le_mul_of_nonneg_left (b i) (hw i))
  simp only [mul_add,sum_add_distrib,←sum_mul,mass,one_mul] at h
  simpa only [inner_sum,real_inner_smul_right] using h

def excess (d τ : ℝ) := max (d/τ-1) 0

-- The majorant is tight at the water-filled spectrum.
theorem fill_tangent {ι : Type} [Fintype ι] (d : ι → ℝ) (τ : ℝ)
    (p : 0 < τ) (budget : ∑ i, (max (d i) τ)^2 = 1) :
    (Fintype.card ι : ℝ) + 2 * (∑ i, excess (d i) τ) +
      (∑ i, (excess (d i) τ)^2) = (τ⁻¹)^2 ∧
    τ⁻¹ - (∑ i, excess (d i) τ*d i) = ∑ i, max (d i) τ := by
  have q (i : ι) : 1+excess (d i) τ = max (d i) τ/τ := by
    unfold excess
    rcases le_total (d i) τ with l|l
    · rw [max_eq_right (sub_nonpos.mpr ((div_le_one p).mpr l)),max_eq_right l,div_self p.ne',add_zero]
    · rw [max_eq_left (sub_nonneg.mpr ((one_le_div p).mpr l)),max_eq_left l]
      ring
  have count : ∑ i, (1+excess (d i) τ)^2 = (τ⁻¹)^2 := by
    simp only [q,div_eq_mul_inv,mul_pow,←sum_mul,budget,one_mul]
  constructor
  · simp only [add_sq,one_pow,mul_one,sum_add_distrib,←mul_sum,sum_const,card_univ,
      nsmul_eq_mul] at count
    linarith
  · have l := sum_congr (s₁:=univ) rfl (fun i _ => support_equal (d i) τ p)
    change (∑ i, max (d i) τ) = ∑ i, ((max (d i) τ)^2/(2*τ) +
      τ/2*(1+excess (d i) τ)^2-excess (d i) τ*d i) at l
    simp only [sum_sub_distrib,sum_add_distrib,div_eq_mul_inv,←sum_mul,←mul_sum,budget,count] at l
    rw [l]
    field_simp
    ring
-- The singular-frame input consists of three explicit scalar identities
-- for B = -U diag(excess) V^T. No Jensen or trace inequality is assumed.
theorem moment_fill {ι κ : Type} [Fintype ι] [Fintype κ]
    (A : Set E) (N : E → ℝ)
    (radius : ∀ a ∈ A, ‖a‖^2 ≤ (Fintype.card κ : ℝ))
    (neg : ∀ a ∈ A, -a ∈ A)
    (cap : ∀ x, ∀ a ∈ A, ⟪x,a⟫ ≤ N x)
    (attain : ∀ x, ∃ a ∈ A, ⟪x,a⟫ = N x)
    (w : ι → ℝ) (x : ι → E) (hw : ∀ i, 0 ≤ w i)
    (mass : ∑ i, w i = 1) (unit : ∀ i, ‖x i‖ = 1)
    (d : κ → ℝ) (τ : ℝ) (p : 0 < τ)
    (budget : ∑ i, (max (d i) τ)^2 = 1)
    (B : E) (nuc : N B = ∑ i, excess (d i) τ)
    (fro : ‖B‖^2 = ∑ i, excess (d i) τ ^ 2)
    (dot : ⟪B,∑ i, w i • x i⟫ = -(∑ i, excess (d i) τ*d i)) :
    ∑ i, w i*N (x i) ≤ ∑ j, max (d j) τ := by
  obtain ⟨count,eq⟩ := fill_tangent d τ p budget
  have h := affine_expectation w x hw mass N B τ⁻¹
    (fun i => tangent A N _ radius neg cap attain B _ _ (unit i)
      (inv_pos.mpr p).le (by rw [nuc,fro,count]))
  rw [dot] at h
  linarith only [h,eq]
end NNM
