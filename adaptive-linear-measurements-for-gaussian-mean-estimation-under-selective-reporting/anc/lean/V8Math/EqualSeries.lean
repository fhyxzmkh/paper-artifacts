import V8Math.EqualTerms

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace EqualGroups

def geoCap (j : ℕ) (z : ℝ) :=
  z^j*((j:ℝ)^2/(1-z)+2*j*z/(1-z)^2+z*(1+z)/(1-z)^3)

theorem geo_step {z : ℝ} (hz : z < 1) (j : ℕ) :
    geoCap j z - geoCap (j+1) z = z^j * (j:ℝ)^2 := by
  have hp : 0 < 1-z := sub_pos.mpr hz
  unfold geoCap
  rw [pow_succ]
  push_cast
  field_simp
  ring

theorem geo_bound {z : ℝ} (hz : z < 1) (hp : 0 ≤ z) (n : ℕ) :
    (∑ j ∈ Finset.range n, z^j*(j:ℝ)^2) ≤ z*(1+z)/(1-z)^3 := by
  have hm : 0 ≤ geoCap n z := by
    have ht := sub_pos.mpr hz
    unfold geoCap
    positivity
  have he := Finset.sum_range_sub (fun j => geoCap j z) n
  have h₀ : geoCap 0 z = z*(1+z)/(1-z)^3 := by simp [geoCap]
  simp_rw [← geo_step hz]
  have eq : (∑ j ∈ Finset.range n, (geoCap j z - geoCap (j+1) z)) =
      -(∑ j ∈ Finset.range n, (geoCap (j+1) z - geoCap j z)) := by
    simp only [← Finset.sum_neg_distrib,neg_sub]
  rw [eq,he]
  linarith

theorem tail_bound {n : ℕ} (hn : n ≤ 10000) {D : ℝ} (hd : 0 ≤ D) (hb : D ≤ 0.31) :
    (∑ j ∈ Finset.Ico 3 (n+1), term D j) ≤
      0.85*(1+0.85)/(1000000*(1-0.85)^3) := by
  let f (j : ℕ) := 0.85^j*(j:ℝ)^2
  have ht : (∑ j ∈ Finset.Ico 3 (n+1), term D j) ≤
      ∑ j ∈ Finset.Ico 3 (n+1), f j/1000000 := by
    apply Finset.sum_le_sum
    intro j hj
    obtain ⟨ha,hu⟩ := Finset.mem_Ico.mp hj
    have hh := (bounded_term (show 0 < j by omega) (show j ≤ 10000 by omega) hd hb).trans
      (mul_le_mul_of_nonneg_left (power_tail ha (by omega)) (by positivity))
    simpa only [f,mul_div_assoc] using hh
  have hs : Finset.Ico 3 (n+1) ⊆ Finset.range (n+1) :=
    fun i hi => Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
  have hm : (∑ j ∈ Finset.Ico 3 (n+1), f j) ≤ ∑ j ∈ Finset.range (n+1), f j :=
    Finset.sum_le_sum_of_subset_of_nonneg hs (by intros;unfold f;positivity)
  rw [← Finset.sum_div] at ht
  apply ht.trans
  have hh := hm.trans (geo_bound (by norm_num : (0.85:ℝ)<1) (by norm_num) _)
  exact (div_le_div_of_nonneg_right hh (by norm_num : (0:ℝ) ≤ 1000000)).trans_eq (by ring)

theorem head_split (f : ℕ → ℝ) {n : ℕ} (hn : 2 ≤ n) :
    (∑ j ∈ Finset.Icc 1 n, f j) = f 1 + f 2 + ∑ j ∈ Finset.Ico 3 (n+1), f j := by
  have he : Finset.Icc 1 n = Finset.Ico 1 (n+1) := by
    ext j
    simp only [Finset.mem_Icc,Finset.mem_Ico,Nat.lt_succ_iff]
  rw [he,Finset.sum_Ico_eq_sub _ (by omega),Finset.sum_Ico_eq_sub _ (by omega)]
  rw [show (3:ℕ) = 2+1 by rfl,Finset.sum_range_succ _ 2,Finset.sum_range_succ _ 1]
  ring

theorem sum_lt {n : ℕ} (hn : 2 ≤ n) (hu : n ≤ 10000) {D : ℝ} (hd : 0 ≤ D) (hb : D ≤ 0.31) :
    (∑ j ∈ Finset.Icc 1 n, term D j) < 0.0038 := by
  rw [head_split _ hn,first_term]
  have hs := add_le_add (add_le_add
    (div_le_div_of_nonneg_right hb (by norm_num : (0:ℝ) ≤ 100)) (second_term hd hb))
    (tail_bound hu hd hb)
  exact hs.trans_lt (by norm_num)

theorem grouped_chi_of_size {A : Measure ℝ} [IsProbabilityMeasure A] {d : ℝ}
    (hm : MatchesGaussian A 2) (hd : GaussianChiSquare A d) (hb : √d ≤ 0.31)
    {n : ℕ} (hn : n = 10000) :
    ∃ e : ℝ, GaussianChiSquare (standardizedLaw A n) e ∧ √e < 0.0038 := by
  obtain ⟨e,he,hh⟩ := paper_conv (b := n) (by omega) hm hd
  refine ⟨e,he,hh.trans_lt ?_⟩
  have hs := sum_lt (show 2 ≤ n by omega) hn.le (Real.sqrt_nonneg d) hb
  apply lt_of_eq_of_lt _ hs
  apply Finset.sum_congr rfl
  intro j _
  rw [term,hn,Nat.cast_ofNat]

theorem grouped_chi {A : Measure ℝ} [IsProbabilityMeasure A] {d : ℝ} (hm : MatchesGaussian A 2)
    (hd : GaussianChiSquare A d) (hb : √d ≤ 0.31) :
    ∃ e : ℝ, GaussianChiSquare (standardizedLaw A 10000) e ∧ √e < 0.0038 :=
  grouped_chi_of_size hm hd hb rfl

end EqualGroups

end
end V8.RealModel
