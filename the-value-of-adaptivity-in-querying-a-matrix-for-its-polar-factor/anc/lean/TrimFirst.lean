import CropMean
import GramTests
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

lemma trimmed_loss {H : E →ₗ[ℝ] Mat} {Q A : Mat} (q : Trim (meanGram H) Q)
    {f : E → ℝ} (hf : ∀ x, tested A (H x) (f x)) (hi : Integrable f γ) :
    ((1-Q)*meanGram H).trace ≤ 2*∫ x, f x ∂γ := by
  have a := loss_int H q.toCut
  have hh (x : E) : fsq (H x * (1-Q)) ≤ f x + (1-Q).trace := by
    have h := (abs_le.mp (hf x (1-Q) 1 q.toCut.compl (by simp))).2
    simp only [testG,one_mul] at h
    unfold fsq
    have t := fsq_pos (A*(1-Q))
    unfold fsq at t
    linarith
  have h := integral_mono a.1 (hi.add (integrable_const (1-Q).trace)) hh
  erw [a.2,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at h
  linarith [q.lost]

lemma crop_near {A X B P Q : Mat} {f : ℝ}
    (h : tested A X f) (hb : Bᵀ*B=1) (p : Cut P) (q : Cut Q) :
    |testG B (P*(X*Q)) + (testG B (A*Q) - (B*Q).trace)| ≤ f + fsq ((1-P)*X) := by
  have g := left_partition p (X*Q) B
  have t := q.right ((1-P)*X)
  rw [Matrix.mul_assoc] at t
  obtain ⟨lo,up⟩ := abs_le.mp ((test_diag hb _).trans t)
  obtain ⟨l,u⟩ := abs_le.mp (h Q B q hb)
  exact abs_le.mpr ⟨by linarith,by linarith⟩

lemma scalar_recenter {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {f g : Ω → ℝ} {c : ℝ}
    (hi : Integrable f μ) (hg : Integrable g μ)
    (h : ∀ x, |f x + c| ≤ g x) (x : Ω) :
    f x - (∫ y, f y ∂μ) ≤ g x + ∫ y, g y ∂μ := by
  have h1 := integral_mono (hi.add (integrable_const c)).neg hg
    (fun y => (neg_le_abs (f y + c)).trans (h y))
  erw [integral_neg,integral_add hi (integrable_const _),integral_const,probReal_univ,one_smul] at h1
  linarith only [h1,(abs_le.mp (h x)).2]

theorem cropped_first {H : E →ₗ[ℝ] Mat} {P Q A : Mat} (p : Cut P) (q : Cut Q)
    {f : E → ℝ} (hf : ∀ x, tested A (H x) (f x)) (hi : Integrable f γ)
    {b : ℝ} (hb : (∫ x, f x ∂γ) ≤ b)
    (hl : ((1-P)*meanGram (flipG H)).trace ≤ 2*b) :
    ∃ N : E → ℝ, Integrable N γ ∧ (∀ x, deviation (crop H P Q) x 1 ≤ N x) ∧
      (∫ x, N x ∂γ) ≤ 6*b := by
  let T := crop H P Q
  let g (x : E) := f x + fsq ((1-P)*H x)
  have a := remove_int H p
  have hg : Integrable g γ := hi.add a.1
  have e : (∫ x, g x ∂γ) ≤ 3*b := by
    unfold g
    rw [integral_add hi a.1,a.2]
    linarith
  refine ⟨fun x => g x + ∫ y, g y ∂γ, hg.add (integrable_const _),?_,?_⟩
  · intro x
    obtain ⟨B,hB,eB⟩ := sign_trace ((point_pos T x).isHermitian.sub (mean_pos T).isHermitian)
    have aB := test_mean T B
    have t := scalar_recenter aB.1 hg (fun y => crop_near (hf y) hB p q) x
    rw [mul_sub,trace_sub] at eB
    rw [aB.2] at t
    unfold deviation
    rw [← eB]
    exact t
  · rw [integral_add hg (integrable_const _),integral_const,probReal_univ,one_smul]
    linarith

theorem tested_obstruction (H : E →ₗ[ℝ] Mat) (A : Mat)
    {p z d : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    (hz : 0 ≤ z) (op : ∀ x, fsq (H x) ≤ z*‖x‖^2)
    (hd : 0 ≤ d) (massCap : retained H ≤ p)
    {f : E → ℝ} (hi : Integrable f γ) (hb : (∫ x, f x ∂γ) ≤ p*(d*(d+2)))
    (hf : ∀ x, tested A (H x) (f x) ∧ tested Aᵀ ((H x)ᵀ) (f x)) :
    retained H/p ≤ 25/4 * quarter d + √z := by
  obtain ⟨P, pcut⟩ := make_trim (mean_pos (flipG H)).isHermitian
  obtain ⟨Q, qcut⟩ := make_trim (mean_pos H).isHermitian
  have l := (trimmed_loss (A:=Aᵀ) pcut (fun x => (hf x).2) hi).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))
  have r := (trimmed_loss (A:=A) qcut (fun x => (hf x).1) hi).trans
    (mul_le_mul_of_nonneg_left hb (by norm_num))
  obtain ⟨N,hN,maj,cost⟩ := cropped_first (A:=A) pcut.toCut qcut.toCut
    (fun x => (hf x).1) hi hb l
  obtain ⟨lo,up⟩ := removed_mass H pcut.toCut qcut.toCut
  apply trimmed_obstruction (crop H P Q) (cap_left_crop qcut.toCut pcut)
    (cap_crop pcut.toCut qcut) hp dim hz _ hd ((div_le_one hp).mpr massCap)
    (le_refl (d*(d+2))) _ (up.trans massCap) hN maj
  · linarith only [cost]
  · intro x
    rw [← fsq_sum]
    exact (pcut.toCut.left _).trans ((qcut.toCut.right _).trans (op x))
  · rw [le_div_iff₀ hp,sub_mul,div_mul_cancel₀ _ hp.ne']
    linarith only [l,r,lo]

end
end Polar

#print axioms Polar.trimmed_loss
#print axioms Polar.crop_near
#print axioms Polar.scalar_recenter
#print axioms Polar.cropped_first
#print axioms Polar.tested_obstruction
