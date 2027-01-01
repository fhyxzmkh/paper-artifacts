import Residual
open Finset
noncomputable section
namespace NNM
variable {ι E : Type} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]

-- J has exactly h indices. All larger means are convex averages of these.
theorem stable_mean (J : Finset ι) (S : ι → Finset ι) (z : ι → E) (s η D : ℝ)
    (hs : s ≤ 1) (eq : ∀ i, J.card = (S i).card)
    (p : 0 < (J.card : ℝ)) (f : 0 < (Jᶜ.card : ℝ))
    (diam : ∀ i j, ‖z i-z j‖ ≤ D) (err : ∀ i, ‖mix S s z i‖ ≤ η) :
    ‖avg J z‖ ≤ η + (1-s)*((Jᶜ.card : ℝ)*D/J.card) := by
  let v := fun i => mix S s z i + (1-s) • (avg J z - avg (S i) z)
  have b (i : ι) : ‖v i‖ ≤ η + (1-s)*((Jᶜ.card : ℝ)*D/J.card) := by
    apply (norm_add_le _ _).trans
    apply add_le_add (err i)
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (sub_nonneg.mpr hs)]
    apply mul_le_mul_of_nonneg_left _ (sub_nonneg.mpr hs)
    rw [le_div_iff₀ p,mul_comm]
    exact contract J (S i) z D diam (eq i) p f
  have e : (∑ i ∈ J, v i) = (J.card : ℝ) • avg J z := by
    have idv (i : ι) : v i = s • z i + (1-s) • avg J z := by
      unfold v mix
      module
    simp only [idv,sum_add_distrib,←Finset.smul_sum,sum_const,←Nat.cast_smul_eq_nsmul ℝ]
    rw [←scaled_avg J z p]
    module
  have a := (norm_sum_le J v).trans (sum_le_card_nsmul J (fun i => ‖v i‖) _ (fun i _ => b i))
  rw [e,norm_smul,Real.norm_eq_abs,abs_of_pos p,nsmul_eq_mul] at a
  exact le_of_mul_le_mul_left a p

theorem noise_constants (δ η D t : ℝ) (p : 0 < δ) (q : 2*δ ≤ 1)
    (nn : 0 ≤ η) (bound : D*δ ≤ 2*η*(1-δ)) (ratio : t*(1-δ) = δ) :
    η + (1-2*δ)*t*D ≤ 3*η ∧ η + (3-2*δ)*t*D ≤ 7*η ∧
    η + (5-2*δ)*t*D ≤ 11*η := by
  have u : t*D ≤ 2*η := by
    apply le_of_mul_le_mul_right _ (show 0 < 1-δ by linarith)
    linarith only [bound,congrArg (fun a : ℝ => a*D) ratio]
  have v : 0 ≤ 1-2*δ := by linarith
  have a := mul_le_mul_of_nonneg_left u v
  have b := mul_nonneg p.le nn
  constructor
  · linarith
  constructor <;> linarith
end NNM

