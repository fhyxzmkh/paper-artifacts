import Selection
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper Filter Topology
namespace Comparison
variable {Ω : Type} [Fintype Ω]

def sqMean (P a : Ω → ℝ) := ∑ i, P i * (a i)^2

lemma weighted_cs {P : Ω → ℝ} (hp : ∀ i, 0 ≤ P i) (a b : Ω → ℝ) :
    ∑ i, P i * (a i * b i) ≤ Real.sqrt (sqMean P a * sqMean P b) := by
  apply Real.le_sqrt_of_sq_le
  exact Finset.sum_sq_le_sum_mul_sum_of_sq_le_mul
    (s:=Finset.univ) (f:=fun i => P i * (a i)^2)
    (g:=fun i => P i * (b i)^2) (r:=fun i => P i * (a i * b i))
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hp i) (sq_nonneg _)) (fun _ _ => le_of_eq (by ring))

lemma pointwise_change {p v a z R d X : ℝ}
    (hp : 0 < p) (hr : 1 ≤ R*p) (hv : |v| ≤ 1/2)
    (hx : |p-1| + 2*|v| ≤ d+X) :
    (a+z)^2 * ((1+2*|v|)/p) ≤
      2*R*z^2 + 4*R*(|a| * |z|) + (1+R*d)*a^2 + R*(a^2*X) := by
  have hR : 0 < R := pos_of_mul_pos_left (zero_lt_one.trans_le hr) hp.le
  have w : 0 ≤ (1+2*|v|)/p := by positivity
  have w1 : (1+2*|v|)/p ≤ 2*R := (div_le_iff₀ hp).mpr (by linarith)
  have w2 : (1+2*|v|)/p ≤ 1+R*(d+X) := by
    apply (div_le_iff₀ hp).mpr
    have hx' : 0 ≤ d+X := le_trans (by positivity) hx
    linarith only [hx,neg_le_abs (p-1),mul_le_mul_of_nonneg_right hr hx']
  have h : (a+z)^2 ≤ a^2 + (z^2 + 2*(|a| * |z|)) := by
    rw [← abs_mul]
    linarith only [le_abs_self (a*z)]
  linarith only [mul_le_mul_of_nonneg_right h w,
    mul_le_mul_of_nonneg_left w2 (sq_nonneg a),
    mul_le_mul_of_nonneg_left w1 (by positivity : 0 ≤ z^2 + 2*(|a| * |z|))]

variable {T : ℕ}

/-- D = a + z = c sqrt(n) p v. X absorbs the nonuniform part of
the reference-density error and twice the tilt. No lower bound on P. -/
theorem change_base (g : LinearRow T) (n : ℕ)
    (P p a z X : Row T → ℝ) (R d c : ℝ) (hP : ∀ i, 0 ≤ P i)
    (hp : ∀ i, 0 < p i) (hR : ∀ i, 1 ≤ R*p i)
    (hb : ∀ i, g.base.weight i = P i * p i)
    (hz : ∀ i, a i + z i = c * Real.sqrt n * p i * g.v i)
    (hx : ∀ i, |p i-1| + 2*|g.v i| ≤ d + X i) :
    c^2 * (n:ℝ) * g.energy ≤
      2*R*sqMean P z + 4*R*Real.sqrt (sqMean P a * sqMean P z) +
      (1+R*d)*sqMean P a + R*Real.sqrt (sqMean P (fun i => a i ^2) * sqMean P X) := by
  have hr : 0 < R := pos_of_mul_pos_left (zero_lt_one.trans_le (hR (fun _ => true)))
    (hp _).le
  have h1 := weighted_cs hP (fun i => |a i|) (fun i => |z i|)
  simp only [sqMean,sq_abs] at h1
  have h2 := weighted_cs hP (fun i => a i^2) X
  refine le_trans ?_ (add_le_add
    (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left h1
      (by positivity : 0 ≤ 4*R))) le_rfl) (mul_le_mul_of_nonneg_left h2 hr.le))
  unfold LinearRow.energy LinearRow.moment sqMean
  simp only [Finset.mul_sum,← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  have h := mul_le_mul_of_nonneg_left
    (pointwise_change (hp i) (hR i) (g.small i) (hx i) (a:=a i) (z:=z i)) (hP i)
  rw [hz i] at h
  rw [hb i]
  have hn := Real.sq_sqrt (Nat.cast_nonneg n : 0 ≤ (n:ℝ))
  have he : (c * Real.sqrt n * p i * g.v i)^2 * ((1+2*|g.v i|)/p i) =
      c^2 * (n:ℝ) * p i * |g.v i|^2 * (1+2*|g.v i|) := by
    simp only [mul_pow,hn,sq_abs]
    have hi := hp i
    field_simp
  rw [he] at h
  linarith only [h]

#print axioms change_base
end Comparison
