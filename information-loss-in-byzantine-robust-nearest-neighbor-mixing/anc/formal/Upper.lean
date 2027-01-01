import Basic
open Finset
noncomputable section
namespace NNM
variable {ι E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma pair_exchange (x : ι → E) (i : ι) (H S : Finset ι)
    (near : Near x i S) (eq : S.card = H.card) (p : 0 < (H.card : ℝ))
    [DecidableEq ι] :
    (H.card : ℝ) * ‖avg S x - avg H x‖ ≤ 2 * ∑ j ∈ H \ S, ‖x j - x i‖ := by
  have u : (S \ H).card = (H \ S).card := by
    rw [card_sdiff,card_sdiff,eq,inter_comm]
  have w : (∑ j ∈ S \ H, ‖x j - x i‖) ≤ ∑ j ∈ H \ S, ‖x j - x i‖ := by
    by_cases c : 0 < (H \ S).card
    · apply le_of_mul_le_mul_left _ (show 0 < ((H \ S).card : ℝ) by exact_mod_cast c)
      have ht : ((H \ S).card : ℝ) * (∑ j ∈ S \ H, ‖x j-x i‖) ≤
          ((S \ H).card : ℝ) * ∑ k ∈ H \ S, ‖x k-x i‖ := by
        have w' := sum_le_sum (s := S \ H) (fun j hj => sum_le_sum (s := H \ S)
          (fun k hk => near j (mem_sdiff.mp hj).1 k (mem_sdiff.mp hk).2))
        simpa only [sum_const,nsmul_eq_mul,← mul_sum] using w'
      rw [u] at ht
      exact ht
    · have hv : H \ S = ∅ := card_eq_zero.mp (by omega)
      have hu : S \ H = ∅ := card_eq_zero.mp (by omega)
      simp [hv,hu]
  let z := fun j => x j - x i
  have key : (H.card : ℝ) • (avg S x - avg H x) =
      (∑ j ∈ S \ H, z j) - ∑ j ∈ H \ S, z j := by
    rw [smul_sub, scaled_avg H x p, ← eq, scaled_avg S x (by rwa [eq]), sum_sdiff_sub_sum_sdiff]
    simp only [z, sum_sub_distrib, sum_const,eq]
    abel
  rw [← abs_of_pos p, ← Real.norm_eq_abs, ← norm_smul, key]
  exact (norm_sub_le _ _).trans ((add_le_add ((norm_sum_le _ z).trans w)
    (norm_sum_le _ z)).trans (by rw [two_mul]))

lemma first_spread (x : ι → E) (H : Finset ι) (S : ι → Finset ι)
    (near : ∀ i ∈ H, Near x i (S i))
    (count : ∀ i ∈ H, (S i).card ≤ H.card)
    (pos : ∀ i ∈ H, 0 < ((S i).card : ℝ)) (p : 0 < (H.card : ℝ)) :
    (H.card : ℝ) * ∑ i ∈ H, ‖avg (S i) x - avg H x‖ ≤
      2 * ∑ i ∈ H, ∑ j ∈ H, ‖x j - x i‖ := by
  rw [mul_sum,mul_sum]
  refine sum_le_sum fun i hi => ?_
  have c := compare_sums (S i) H (count i hi) (fun j => ‖x j-x i‖) (near i hi)
  have v : (H.card : ℝ) * ‖avg (S i) x - x i‖ ≤ ∑ j ∈ H, ‖x j - x i‖ := by
    apply le_of_mul_le_mul_left _ (pos i hi)
    rw [mul_left_comm]
    exact (mul_le_mul_of_nonneg_left (avg_bound (S i) x (x i) (pos i hi)) p.le).trans c
  have t := norm_sub_le_norm_sub_add_norm_sub (avg (S i) x) (x i) (avg H x)
  rw [norm_sub_rev (x i) (avg H x)] at t
  nlinarith only [mul_le_mul_of_nonneg_left t p.le,v,avg_bound H x (x i) p]

variable [Fintype ι] [DecidableEq ι]
lemma second_spread (x : ι → E) (H : Finset ι) (S : ι → Finset ι)
    (near : ∀ i ∈ H, Near x i (S i))
    (eq : ∀ i ∈ H, (S i).card = H.card)
    (p : 0 < (H.card : ℝ)) :
    (H.card : ℝ) * (∑ i ∈ H, ‖avg (S i) x - avg H x‖ ^ 2) ≤
      16 * (Hᶜ.card : ℝ) * ∑ j ∈ H, ‖x j - avg H x‖ ^ 2 := by
  let v := fun j => ‖x j - avg H x‖ ^ 2
  have point (i : ι) (hi : i ∈ H) :
      (H.card : ℝ)^2 * ‖avg (S i) x - avg H x‖ ^ 2 ≤
        8 * (Hᶜ.card : ℝ) * ∑ j ∈ H, (v j + v i) := by
    have num : (H \ S i).card ≤ Hᶜ.card := by
      refine le_trans (card_le_card (show H \ S i ⊆ (S i)ᶜ from
        fun j hj => mem_compl.mpr (mem_sdiff.mp hj).2)) ?_
      rw [card_compl,card_compl,eq i hi]
    have t := pair_exchange x i H (S i) (near i hi) (eq i hi) p
    rw [←mul_pow]
    refine (pow_le_pow_left₀ (by positivity) t 2).trans ?_
    rw [mul_pow]
    have v1 := cs (H \ S i) (fun j => ‖x j-x i‖)
    have v2 : (∑ j ∈ H \ S i, ‖x j-x i‖^2) ≤ 2 * ∑ j ∈ H, (v j + v i) := by
      refine (sum_le_sum_of_subset_of_nonneg sdiff_subset (fun _ _ _ => sq_nonneg _)).trans ?_
      rw [mul_sum]
      refine sum_le_sum fun j hj => ?_
      have tri := norm_sub_le_norm_sub_add_norm_sub (x j) (avg H x) (x i)
      rw [norm_sub_rev (avg H x) (x i)] at tri
      dsimp [v]
      nlinarith only [sq_nonneg (‖x j-avg H x‖-‖x i-avg H x‖),
        pow_le_pow_left₀ (norm_nonneg _) tri 2]
    have mul := mul_le_mul (show ((H \ S i).card : ℝ) ≤ Hᶜ.card by exact_mod_cast num) v2
      (by positivity) (by positivity)
    nlinarith only [v1.trans mul]
  have all := sum_le_sum point
  rw [← mul_sum, ← mul_sum] at all
  have sm : (∑ i ∈ H, ∑ j ∈ H, (v j + v i)) = 2 * (H.card : ℝ) * ∑ j ∈ H, v j := by
    simp only [sum_add_distrib,sum_const,nsmul_eq_mul,← mul_sum]
    ring
  rw [sm] at all
  apply le_of_mul_le_mul_left _ p
  dsimp [v] at all
  nlinarith only [all]
end NNM
