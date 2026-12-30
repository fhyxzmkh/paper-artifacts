import Linear
import Diagonal
set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section
open Paper
namespace Sprint
variable {T n : ℕ} (F : Frame T) (p : Budget) (ht : 0 < T)

include ht in
lemma B_diag (z : Row T) : |B F z z| ≤ 38/(T:ℝ) := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have g (u : Book T) (hu : ortho (trn u)) : |Bpart F u z z| ≤ 1 := by
    have e (i : Fin T) : |F.tau i * (pr (u i) z * pr (u i) z)| = pr (u i) z ^ 2 := by
      have t : |F.tau i| = 1 := by nlinarith [sq_abs (F.tau i),F.unit i,abs_nonneg (F.tau i)]
      rw [abs_mul,t,one_mul,← sq,abs_of_nonneg (sq_nonneg _)]
    unfold Bpart
    exact (Finset.abs_sum_le_sum_abs _ _).trans_eq (by simp only [e,parseval ht hu])
  rw [B,abs_mul,abs_of_pos (by positivity : (0:ℝ)<19/T)]
  exact (mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans
    (add_le_add (g _ F.hut) (g _ F.hvt))) (by positivity)).trans_eq (by ring)

theorem B_single (x : Row T) :
    ∑ z, (channel F p ht).weight x z * B F z z ^ 2 ≤ (38/(T:ℝ))^2 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) fun z _ =>
    mul_le_mul_of_nonneg_left (show B F z z ^ 2 ≤ (38/(T:ℝ))^2 by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (B_diag F ht z) 2)
      ((channel F p ht).nonneg x z)).trans_eq ?_
  rw [← Finset.sum_mul,Channel.mass,one_mul]

theorem single_bound (hT : (10:ℝ)^12 ≤ T) (fh : (n:ℝ)/T ≤ 1001/100000) :
    Single F (channel F p ht) n := by
  intro j x i
  let Q := channel F p ht
  let q := Q.weight (x i)
  let l := linShift F j Q x i
  have e (z : Row T) : q z * lin F j Q x i z ^ 2 ≤
      (1001/1000)*(q z * A F j z z ^ 2) +
      2002*(q z * B F z z ^ 2 + q z * l z ^ 2) := by
    rw [lin_eq]
    have g : (B F z z + l z)^2 ≤ 2*(B F z z ^ 2 + l z ^ 2) := by
      nlinarith only [sq_nonneg (B F z z - l z)]
    have m := (young (A F j z z) (B F z z + l z)).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left g (by norm_num : (0:ℝ)≤1001)))
    exact (mul_le_mul_of_nonneg_left m (Q.nonneg _ _)).trans_eq (by unfold q;ring)
  refine (center_le Q (x i) (lin F j Q x i)).trans
    ((Finset.sum_le_sum (s:=Finset.univ) fun z _ => e z).trans ?_)
  simp only [Finset.sum_add_distrib,← Finset.mul_sum]
  refine (add_le_add (mul_le_mul_of_nonneg_left (A_single F p ht j (x i)) (by norm_num))
    (mul_le_mul_of_nonneg_left (add_le_add (B_single F p ht (x i))
      (shift_bound F p ht j hT fh x i)) (by norm_num))).trans ?_
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  field_simp
  linarith

theorem finite_risk (hT : (10:ℝ)^12 ≤ T) (hn : 0 < n)
    (fl : 999/100000 ≤ (n:ℝ)/T) (fh : (n:ℝ)/T ≤ 1001/100000) :
    4 * jointRisk n (channel F p ht) ≤ 1-79/10000*p.a^2 :=
  risk_of_rows F p ht hn fl fh (single_bound F p ht hT fh) (pair_bound F p ht hT)

#print axioms finite_risk
end Sprint
