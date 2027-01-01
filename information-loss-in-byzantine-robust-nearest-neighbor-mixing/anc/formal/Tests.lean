import Gram
import Spectrum
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {ι κ ρ E : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def joint (J X : ι → E) := ∑ i, ⟪J i,X i⟫
def gramCost (G : ι → ι → ℝ) (c : ι → ℝ) :=
  Real.sqrt (∑ i, ∑ j, c i * (c j * G j i))

lemma gram_cost_eq (G : ι → ι → ℝ) (R : ι → E)
    (hg : ∀ i j, G i j = ⟪R i,R j⟫) (c : ι → ℝ) :
    gramCost G c = ‖combine c R‖ := by
  have h := combine_inner c c R
  rw [real_inner_self_eq_norm_sq] at h
  simp only [gramCost,hg,← h, Real.sqrt_sq (norm_nonneg _)]

-- Any unit-vector decomposition of J modulo the mixed span is valid.
-- Choosing right singular directions gives the nuclear penalty in the paper.
theorem residual_penalty (J P R : ι → E) (G : ι → ι → ℝ)
    (hg : ∀ i j, G i j = ⟪R i,R j⟫)
    (e : ρ → E) (c : ρ → ι → ℝ) (unit : ∀ k, ‖e k‖ ≤ 1)
    (orth : ∀ i, ⟪J i - ∑ k, c k i • e k,R i⟫ = 0) :
    joint J P - ∑ k, gramCost G (c k) ≤ joint J (fun i => P i+R i) := by
  have id (i : ι) : ⟪J i,R i⟫ = ∑ k, c k i * ⟪e k,R i⟫ := by
    have h := orth i
    rw [inner_sub_left,sub_eq_zero] at h
    simpa only [sum_inner,real_inner_smul_left] using h
  simp only [joint,inner_add_right,sum_add_distrib,id]
  rw [sub_eq_add_neg,← Finset.sum_neg_distrib,sum_comm (f:=fun i k => c k i * ⟪e k,R i⟫)]
  apply add_le_add le_rfl
  apply sum_le_sum
  intro k _
  rw [gram_cost_eq G R hg]
  have t := abs_real_inner_le_norm (e k) (combine (c k) R)
  have v := t.trans (mul_le_of_le_one_left (norm_nonneg _) (unit k))
  simpa only [combine,inner_sum,real_inner_smul_right] using (abs_le.mp v).1

def testRows (w : ι → ℝ) (D : E) (a : κ → ι → ℝ) (H : κ → E) (i : ι) :=
  w i • D + ∑ j, a j i • H j
theorem test_expand (w : ι → ℝ) (D : E) (a : κ → ι → ℝ) (H : κ → E) (X : ι → E) :
    joint (testRows w D a H) X =
    ⟪D,combine w X⟫ + ∑ j, ⟪H j,combine (a j) X⟫ := by
  simp only [joint,testRows,combine,inner_add_left,sum_inner,inner_sum,
    real_inner_smul_left,real_inner_smul_right,sum_add_distrib]
  rw [sum_comm (f:=fun i j => a j i * ⟪H j,X i⟫)]

theorem verified_action (P R : ι → E) (w : ι → ℝ) (D B : E)
    (a : κ → ι → ℝ) (H : κ → E) (cost : κ → ℝ)
    (G : ι → ι → ℝ) (hg : ∀ i j, G i j = ⟪R i,R j⟫)
    (e : ρ → E) (c : ρ → ι → ℝ) (unit : ∀ k, ‖e k‖ ≤ 1)
    (orth : ∀ i, ⟪testRows w D a H i - ∑ k, c k i • e k,R i⟫ = 0)
    (t K m p scale : ℝ) (ht : 0 ≤ t) (sc : 0 < scale)
    (sm : 1 ≤ m) (bg : m ≤ p)
    (support : ∀ j, ⟪H j,combine (a j) (fun i => P i+R i)⟫ ≤ cost j)
    (major : m ≤ ⟪B,combine w (fun i => P i+R i)⟫ + K) :
    let z := joint (testRows w D a H) P - (∑ k, gramCost G (c k)) - (∑ j, cost j) - t*K
    (t + min z (z/p))/scale ≤
      ⟪scale⁻¹ • (D+t • B),combine w (fun i => P i+R i)⟫/m := by
  have h := residual_penalty _ P R G hg e c unit orth
  rw [test_expand w D a H (fun i => P i+R i)] at h
  let M := combine w (fun i => P i+R i)
  have b := spectral_payoff ⟪D+t • B,M⟫ (joint (testRows w D a H) P) _ (∑ k, gramCost G (c k)) _ K ⟪B,M⟫ t m p ht
    (by rw [inner_add_left,real_inner_smul_left,add_sub_cancel_right];exact h)
    (sum_le_sum (s:=univ) (fun j _ => support j)) major sm bg
  rw [real_inner_smul_left,mul_div_assoc,←div_eq_inv_mul]
  exact div_le_div_of_nonneg_right b sc.le
end NNM
