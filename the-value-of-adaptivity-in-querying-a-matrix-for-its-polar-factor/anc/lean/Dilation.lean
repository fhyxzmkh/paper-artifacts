import GaussianSix
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open InnerProductSpace

local notation "Big" => Matrix (I ⊕ I) (I ⊕ I) ℝ

def dilate (H : E →ₗ[ℝ] Mat) : E →ₗ[ℝ] Big where
  toFun x := fromBlocks 0 (H x) (H x)ᵀ 0
  map_add' := by intros; simp [fromBlocks_add]
  map_smul' := by intros; simp [fromBlocks_smul]

omit [DecidableEq I] [Fintype I] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dilate_sym (H : E →ₗ[ℝ] Mat) (x : E) : (dilate H x)ᵀ = dilate H x := by
  simp [dilate,fromBlocks_transpose]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dilate_square (H : E →ₗ[ℝ] Mat) (x : E) :
    dilate H x ^ 2 = fromBlocks (H x * (H x)ᵀ) 0 0 ((H x)ᵀ*H x) := by
  simp [dilate,sq,fromBlocks_multiply]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
lemma dilate_six (H : E →ₗ[ℝ] Mat) (x : E) :
    (dilate H x ^ 6).trace = 2 * (((H x)ᵀ*H x)^3).trace := by
  rw [pow_mul _ 2 3,dilate_square]
  simp only [pow_succ,pow_zero,Matrix.one_mul,fromBlocks_multiply,
    Matrix.mul_zero,Matrix.zero_mul,add_zero,zero_add,trace_fromBlocks]
  simp only [← Matrix.mul_assoc]
  rw [trace_mul_cycle]
  simp only [← Matrix.mul_assoc]
  ring

def marginal (R : E → Mat) : Prop :=
  ∀ W : Mat, (∫ x, (Wᵀ*W*R x).trace ∂γ) ≤ 2*(Wᵀ*W).trace

omit [DecidableEq I] in
lemma test_int (R : E → Mat) (hr : ∀ i j, (fun x => R x i j) ∈ moments E)
    (A : Mat) : Integrable (fun x => (A*R x).trace) γ := by
  simp only [Matrix.trace,diag_apply,Matrix.mul_apply]
  exact integrable_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ =>
    (mom_int (hr j i)).const_mul _))

omit [DecidableEq I] in
lemma mom_mat_mul (A B : E → Mat)
    (ha : ∀ i j, (fun x => A x i j) ∈ moments E)
    (hb : ∀ i j, (fun x => B x i j) ∈ moments E) (i j : I) :
    (fun x => (A x * B x) i j) ∈ moments E := by
  simp only [Matrix.mul_apply]
  intro p hp
  exact memLp_finsetSum _ fun l _ => ((moments E).mul_mem (ha i l) (hb l j)) p hp

lemma cap_from_marginals (H : E →ₗ[ℝ] Mat)
    (hl : marginal (fun x => H x * (H x)ᵀ)) (hr : marginal (fun x => (H x)ᵀ*H x)) :
    varCap (dilate H) := by
  have l := test_int (fun x => H x * (H x)ᵀ) (mom_mat_mul H (fun x => (H x)ᵀ)
    (mom_entry H) (fun i j => mom_entry H j i))
  have r := test_int (fun x => (H x)ᵀ*H x) (mom_mat_mul (fun x => (H x)ᵀ) H
    (fun i j => mom_entry H j i) (mom_entry H))
  suffices ∀ A B C D : Mat,
      (∫ x, ((fromBlocks A B C D)ᵀ * fromBlocks A B C D * dilate H x ^ 2).trace ∂γ) ≤
      2*((fromBlocks A B C D)ᵀ * fromBlocks A B C D).trace by
    intro W
    rw [← fromBlocks_toBlocks W]
    apply this
  intro A B C D
  simp only [dilate_square,fromBlocks_transpose,fromBlocks_multiply,Matrix.mul_zero,
    add_zero,zero_add,trace_fromBlocks]
  rw [integral_add (l _) (r _)]
  simp only [add_mul,trace_add]
  rw [integral_add (l _) (l _),integral_add (r _) (r _)]
  linarith only [hl A,hl C,hr B,hr D]

theorem gram_six (H : E →ₗ[ℝ] Mat)
    (hl : marginal (fun x => H x * (H x)ᵀ)) (hr : marginal (fun x => (H x)ᵀ*H x)) :
    (∫ x, (((H x)ᵀ*H x)^3).trace ∂γ) ≤ 120 * (Fintype.card I : ℝ) := by
  have h := gaussian_six (dilate H) (dilate_sym H) (cap_from_marginals H hl hr)
  simp only [powerMean,dilate_six,integral_const_mul,Fintype.card_sum,Nat.cast_add] at h
  linarith

end
end Polar

#print axioms Polar.dilate_sym
#print axioms Polar.dilate_square
#print axioms Polar.dilate_six
#print axioms Polar.test_int
#print axioms Polar.mom_mat_mul
#print axioms Polar.cap_from_marginals
#print axioms Polar.gram_six
