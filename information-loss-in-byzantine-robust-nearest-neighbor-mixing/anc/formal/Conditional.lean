import Basic
noncomputable section
namespace NNM

-- Dual: the shift lies in the observed span and pays exactly the offset K.
theorem dual_cert (K b shift norm cost : ℝ) (pos : 0 < norm)
    (cp : 0 < cost) (support : norm ≤ K+b) (c : shift = K) :
    1-((b+shift)/cost)/norm ≤ 1-1/cost := by
  rw [c]
  apply sub_le_sub_left
  rw [div_le_div_iff₀ cp pos]
  rw [div_mul_cancel₀ _ cp.ne']
  linarith

-- Primal: equal nuclear norm on a pair, and the common part bounds the mean reward.
theorem primal_cert (n a b w : ℝ) (wp : 0 < w) (h : a+b ≤ 2*n) :
    1-n/w ≤ max (1-a/w) (1-b/w) := by
  rcases le_total a b with t|t
  · apply le_trans _ (le_max_left _ _)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) wp.le) _
  · apply le_trans _ (le_max_right _ _)
    exact sub_le_sub_left (div_le_div_of_nonneg_right (by linarith) wp.le) _

-- Tangent inequality for the trace square root after diagonalization.
theorem root_support (x y : ℝ) (p : 0 < y) :
    x ≤ (y^2+x^2)/(2*y) := by
  rw [le_div_iff₀ (by positivity)]
  nlinarith [sq_nonneg (x-y)]

-- Coordinate KKT inequality for the filled singular values.
theorem level_support (s q τ : ℝ) (p : 0 < τ) (feas : s ≤ q) :
    (q^2-(max s τ)^2) / (2*τ) ≥ q - max s τ := by
  rw [ge_iff_le,le_div_iff₀ (by positivity)]
  rcases le_total s τ with h|h
  · rw [max_eq_right h]
    nlinarith [sq_nonneg (q-τ)]
  · rw [max_eq_left h]
    nlinarith [sq_nonneg (q-s),mul_nonneg (sub_nonneg.mpr feas) (sub_nonneg.mpr h)]

theorem sum_fill {ι : Type} [Fintype ι] (s q : ι → ℝ) (τ : ℝ)
    (p : 0 < τ) (feas : ∀ i, s i ≤ q i)
    (mass : ∑ i, q i ^ 2 ≤ ∑ i, (max (s i) τ) ^ 2) :
    ∑ i, q i ≤ ∑ i, max (s i) τ := by
  have b := Finset.sum_le_sum (s:=Finset.univ)
    (fun i _ => level_support (s i) (q i) τ p (feas i))
  simp only [div_eq_mul_inv,Finset.sum_sub_distrib,←Finset.sum_mul] at b
  exact sub_nonpos.mp (b.trans (mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr mass) (by positivity)))

-- Scalar identity behind the affine majorant K+<B,D>.
theorem support_equal (d τ : ℝ) (p : 0 < τ) :
    let b := max (d/τ-1) 0
    max d τ = (max d τ)^2/(2*τ) + τ/2*(1+b)^2-b*d := by
  dsimp only
  rcases le_total d τ with h|h
  · rw [max_eq_right h,max_eq_right (sub_nonpos.mpr ((div_le_one p).mpr h))]
    field_simp
    ring
  · rw [max_eq_left h,max_eq_left (sub_nonneg.mpr ((one_le_div p).mpr h))]
    field_simp
    ring
end NNM
