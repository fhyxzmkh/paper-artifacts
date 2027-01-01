import Basic
noncomputable section
namespace NNM

-- If the aggregate dual surplus is negative the lower endpoint on the
-- nuclear norm is used. If positive we use its upper endpoint instead.
theorem spectral_payoff (gain c hp pen cost major b t m p : ℝ)
    (tn : 0 ≤ t) (balance : c - pen ≤ gain - t*b + hp)
    (support : hp ≤ cost) (upper : m ≤ b + major)
    (small : 1 ≤ m) (big : m ≤ p) :
    let s := c - pen - cost - t*major
    t + min s (s/p) ≤ gain/m := by
  have mp : 0 < m := by linarith
  have pp : 0 < p := by linarith
  let s := c - pen - cost - t*major
  change t + min s (s/p) ≤ gain/m
  have h : t*m+s ≤ gain := by
    unfold s
    linarith only [balance,support,mul_le_mul_of_nonneg_left upper tn]
  rw [le_div_iff₀ mp,add_mul]
  apply le_trans _ h
  apply add_le_add le_rfl
  rcases le_total s 0 with e|e
  · exact (mul_le_mul_of_nonneg_right (min_le_left _ _) mp.le).trans (by nlinarith)
  · apply le_trans (mul_le_mul_of_nonneg_right (min_le_right _ _) mp.le)
    exact (mul_le_mul_of_nonneg_left big (div_nonneg e pp.le)).trans (by rw [div_mul_cancel₀ _ pp.ne'])

-- Index-skew paired with coordinate-skew gives a symmetric perturbation
-- and leaves every diagonal and difference block unchanged.
theorem skew_blocks (zi zj ui uj hab hba : ℝ) (sk : hab = -hba) :
    (zi*uj-ui*zj)*hab = (zj*ui-uj*zi)*hba ∧
    (zi*ui-ui*zi)*hab = 0 ∧
    (zi*uj-ui*zj)*hab + (zj*ui-uj*zi)*hab = 0 := by
  rw [sk]
  constructor
  · ring
  constructor <;> ring

theorem skew_mixed {ι : Type} [Fintype ι] (a b z u : ι → ℝ)
    (az : ∑ i, a i * z i = 0) (bz : ∑ i, b i * z i = 0) :
    ∑ i, ∑ j, a i * b j * (z i*u j-u i*z j) = 0 := by
  have e (i j : ι) : a i * b j * (z i*u j-u i*z j) =
      a i*z i*(b j*u j) - a i*u i*(b j*z j) := by ring
  simp only [e,Finset.sum_sub_distrib,←Finset.mul_sum,←Finset.sum_mul,az,bz]
  ring
end NNM
