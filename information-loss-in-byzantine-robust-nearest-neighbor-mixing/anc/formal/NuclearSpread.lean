import NuclearMed
import SpinValue
open Matrix Finset
noncomputable section
namespace NNM

variable {ι I : Type} [Fintype I] [DecidableEq ι]

lemma nuclear_nn (X : Sq I) : 0 ≤ nuclear X := (best_exists X).choose_spec.1

lemma nuc_triangle (X Y Z : Sq I) :
    nuclear (X-Y) ≤ nuclear (X-Z)+nuclear (Y-Z) := by
  obtain ⟨A,h,e⟩ := (best_exists (X-Y)).choose_spec.2.1
  have m : -A ∈ ballSq I := fun v => by simpa [neg_mulVec] using h v
  have u := nuclear_gain (X-Z) _ h
  have v := nuclear_gain (Y-Z) _ m
  change gain _ _ = nuclear (X-Y) at e
  rw [gain_flip,gain_diff] at v
  rw [gain_diff] at e u
  linarith

def totalPair (H : Finset ι) (X : ι → Sq I) :=
  ∑ i ∈ H, ∑ j ∈ H, nuclear (X i-X j)
def totalVar (H : Finset ι) (X : ι → Sq I) :=
  ∑ i ∈ H, nuclear (X i-center H X)^2

lemma pair_spread (H : Finset ι) (X : ι → Sq I) (Z : Sq I) :
    totalPair H X ≤ 2*((H.card:ℝ)-1)*∑ i ∈ H, nuclear (X i-Z) := by
  let r i := nuclear (X i-Z)
  have e (i : ι) (hi : i ∈ H) : ∑ j ∈ H, nuclear (X i-X j) ≤
      (H.card:ℝ)*r i + (∑ j ∈ H, r j)-2*r i := by
    have b (j : ι) : nuclear (X i-X j) ≤ r i + r j - if j=i then 2*r i else 0 := by
      by_cases h : j=i
      · rw [h,ite_eq_left rfl,sub_self,nuc_zero]; linarith
      rw [ite_eq_right h,sub_zero]
      exact nuc_triangle _ _ _
    have l := sum_le_sum (s:=H) (fun j _ => b j)
    simpa only [sum_sub_distrib,sum_add_distrib,sum_const,nsmul_eq_mul,sum_ite_eq',hi,ite_true] using l
  apply (sum_le_sum e).trans
  simp only [sum_sub_distrib,sum_add_distrib,←mul_sum,sum_const,nsmul_eq_mul]
  unfold r
  exact le_of_eq (by ring)

lemma var_spread (H : Finset ι) (X : ι → Sq I) (Z : Sq I) (h : 0 < (H.card:ℝ)) :
    totalVar H X ≤ 4*∑ i ∈ H, nuclear (X i-Z)^2 := by
  let d := nuclear (center H X-Z)
  let r i := nuclear (X i-Z)
  obtain ⟨A,ha,e⟩ := (best_exists (center H X-Z)).choose_spec.2.1
  change gain _ _ = d at e
  rw [gain_diff,gain_center] at e
  have b : (H.card:ℝ)*d ≤ ∑ i ∈ H, r i := by
    have f := sum_le_sum (s:=H) fun i _ => nuclear_gain (X i-Z) A ha
    simp only [gain_diff,sum_sub_distrib,sum_const,nsmul_eq_mul] at f
    rw [←e,mul_sub,mul_inv_cancel_left₀ h.ne']
    exact f
  have q : (H.card:ℝ)*d^2 ≤ ∑ i ∈ H, r i^2 := by
    have l := sum_nonneg (s:=H) (fun i _ => sq_nonneg (r i-d))
    simp only [sub_sq,sum_add_distrib,sum_sub_distrib,sum_const,nsmul_eq_mul,←sum_mul,←mul_sum] at l
    nlinarith [mul_le_mul_of_nonneg_right b (show 0 ≤ d from nuclear_nn _)]
  have u (i : ι) (_ : i ∈ H) :
      nuclear (X i-center H X)^2 ≤ 2*r i^2+2*d^2 := by
    have v : nuclear (X i-center H X) ≤ r i+d := nuc_triangle _ _ _
    nlinarith [sq_nonneg (r i-d),nuclear_nn (X i-center H X)]
  apply (sum_le_sum u).trans
  simp only [sum_add_distrib,sum_const,nsmul_eq_mul,←mul_sum]
  change _ ≤ 4*∑ i ∈ H, r i^2
  linarith
end NNM
