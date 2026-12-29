import SpectralTrim
open Unitary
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

def flipG (H : E →ₗ[ℝ] Mat) : E →ₗ[ℝ] Mat where
  toFun x := (H x)ᵀ
  map_add' := by simp
  map_smul' := by simp

def crop (H : E →ₗ[ℝ] Mat) (P Q : Mat) : E →ₗ[ℝ] Mat where
  toFun x := P*(H x * Q)
  map_add' := by simp [add_mul,mul_add]
  map_smul' := by simp

omit [DecidableEq I] in
lemma test_mean (H : E →ₗ[ℝ] Mat) (B : Mat) :
    Integrable (fun x => testG B (H x)) γ ∧
      (∫ x, testG B (H x) ∂γ) = (B*meanGram H).trace :=
  ⟨test_int _ (point_mom H) B,mean_pair H B⟩

omit [DecidableEq I] in
lemma fsq_mean (H : E →ₗ[ℝ] Mat) :
    Integrable (fun x => fsq (H x)) γ ∧
      (∫ x, fsq (H x) ∂γ) = retained H := by
  have hi (i j : I) : Integrable (fun x => H x i j ^ 2) γ :=
    mom_int ((moments E).pow_mem (mom_entry H i j) 2)
  have row (i : I) := integrable_finsetSum univ (fun j _ => hi i j)
  simp_rw [fsq_sum]
  refine ⟨integrable_finsetSum _ (fun i _ => row i),?_⟩
  rw [integral_finsetSum _ (fun i _ => row i)]
  unfold retained mass
  apply sum_congr rfl
  intro i _
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  simp only [sq]
  rfl

omit [DecidableEq I] in
lemma exp_right (H : E →ₗ[ℝ] Mat) (W : Mat) :
    Integrable (fun x => fsq (H x*W)) γ ∧
    (∫ x, fsq (H x*W) ∂γ) = (W*Wᵀ*meanGram H).trace := by
  simp_rw [fsq_mul]
  exact test_mean H _

lemma cap_crop {H : E →ₗ[ℝ] Mat} {P Q : Mat} (p : Cut P) (q : Trim (meanGram H) Q) :
    marginal (fun x => (crop H P Q x)ᵀ * crop H P Q x) := by
  intro W
  have a := exp_right (crop H P Q) Wᵀ
  have b := exp_right H (Q*Wᵀ)
  have c := integral_mono a.1 b.1 (fun x => by
    change fsq (P*(H x * Q)*Wᵀ) ≤ _
    rw [Matrix.mul_assoc,Matrix.mul_assoc]
    exact p.left _)
  rw [a.2,b.2,transpose_transpose] at c
  change (∫ x, (Wᵀ*W*pointGram (crop H P Q) x).trace ∂γ) ≤ 2*fsq W
  rw [mean_pair]
  exact c.trans ((q.cap Wᵀ).trans_eq (by rw [fsq_trans]))

lemma cap_left_crop {H : E →ₗ[ℝ] Mat} {P Q : Mat} (q : Cut Q)
    (p : Trim (meanGram (flipG H)) P) :
    marginal (fun x => crop H P Q x * (crop H P Q x)ᵀ) := by
  have c := cap_crop q p
  have e (x : E) : crop (flipG H) Q P x = (crop H P Q x)ᵀ := by
    change Q*((H x)ᵀ*P) = (P*(H x*Q))ᵀ
    rw [transpose_mul,transpose_mul,p.sym,q.sym,Matrix.mul_assoc]
  simp only [e,transpose_transpose] at c
  exact c

lemma loss_int (H : E →ₗ[ℝ] Mat) {Q : Mat} (q : Cut Q) :
    Integrable (fun x => fsq (H x*(1-Q))) γ ∧
    (∫ x, fsq (H x*(1-Q)) ∂γ) = ((1-Q)*meanGram H).trace := by
  simp_rw [fsq_right q.compl]
  exact test_mean H _

lemma remove_int (H : E →ₗ[ℝ] Mat) {P : Mat} (p : Cut P) :
    Integrable (fun x => fsq ((1-P)*H x)) γ ∧
    (∫ x, fsq ((1-P)*H x) ∂γ) = ((1-P)*meanGram (flipG H)).trace := by
  have e (x : E) : fsq ((1-P)*H x) = fsq (flipG H x*(1-P)) := by
    rw [← fsq_trans,transpose_mul,p.compl.sym];rfl
  simp_rw [e]
  exact loss_int _ p

lemma removed_mass (H : E →ₗ[ℝ] Mat) {P Q : Mat} (p : Cut P) (q : Cut Q) :
    retained H - ((1-P)*meanGram (flipG H)).trace - ((1-Q)*meanGram H).trace ≤
      retained (crop H P Q) ∧ retained (crop H P Q) ≤ retained H := by
  have a := fsq_mean H
  have b := fsq_mean (crop H P Q)
  have c := remove_int H p
  have d := loss_int H q
  erw [← a.2,← b.2,← c.2,← d.2,← integral_sub a.1 c.1,
    ← integral_sub (a.1.sub c.1) d.1]
  constructor
  · apply integral_mono ((a.1.sub c.1).sub d.1) b.1
    intro x
    change fsq (H x) - fsq ((1-P)*H x) - fsq (H x*(1-Q)) ≤ fsq (P*(H x*Q))
    have h := q.right ((1-P)*H x)
    rw [Matrix.mul_assoc] at h
    linarith only [fsq_split q (H x),left_energy p (H x*Q),h]
  · exact integral_mono b.1 a.1 (fun x => (p.left _).trans (q.right _))

end
end Polar

#print axioms Polar.test_mean
#print axioms Polar.fsq_mean
#print axioms Polar.exp_right
#print axioms Polar.cap_crop
#print axioms Polar.cap_left_crop
#print axioms Polar.loss_int
#print axioms Polar.remove_int
#print axioms Polar.removed_mass
