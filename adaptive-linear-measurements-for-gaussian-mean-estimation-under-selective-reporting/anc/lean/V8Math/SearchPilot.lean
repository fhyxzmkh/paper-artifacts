import V8Math.SearchPass
import V8Math.GrandAverage

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section
namespace Search

theorem pilot_failure_probability {m : ℕ} {μ ε t : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (hm : 0 < m) (ht : 0 < t) :
    (copies P m).real {y | 1/(16*t) < |grandAverage y-(∫ x, x ∂P)|} ≤
      2*exp (-(m:ℝ)/(2304*t^2)) := by
  let _ := hp.1
  let ν := ∫ x, x ∂P
  have hm0 : 0 < (m:ℝ) := by exact_mod_cast hm
  have hEq (y : Fin m → ℝ) : grandAverage y-ν = centeredNode Finset.univ ν y/m := by
    rw [grandAverage,centeredNode,Finset.sum_sub_distrib,Finset.sum_const,Finset.card_univ,
      Fintype.card_fin,nsmul_eq_mul]
    field_simp
  have hset : {y : Fin m → ℝ | 1/(16*t) < |grandAverage y-ν|} ⊆
      {y | (m:ℝ)/(16*t) ≤ |centeredNode Finset.univ ν y|} := by
    intro y hy
    change 1/(16*t) < |grandAverage y-ν| at hy
    rw [hEq,abs_div,abs_of_pos hm0] at hy
    change (m:ℝ)/(16*t) ≤ _
    have hh := (lt_div_iff₀ hm0).mp hy
    linarith only [hh,show 1/(16*t)*(m:ℝ) = (m:ℝ)/(16*t) by ring]
  have hTail := hp.centered_sum_abs_tail he (Finset.univ : Finset (Fin m))
    (show 0 ≤ (m:ℝ)/(16*t) by positivity)
  apply (measureReal_mono hset).trans
  rw [Finset.card_univ,Fintype.card_fin] at hTail
  have hExp : -((m:ℝ)/(16*t))^2/(9*m) = -(m:ℝ)/(2304*t^2) := by
    field_simp
    ring
  rw [hExp] at hTail
  exact hTail

theorem rounded_pilot_failure_probability {n : ℕ} {μ ε t : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) (hn : 0 < n) (ht : 0 < t) :
    let m := ⌈(n:ℝ)/t^2⌉₊
    (copies P m).real {y | 1/(16*t) < |grandAverage y-(∫ x, x ∂P)|} ≤
      2*exp (-(n:ℝ)/(2304*t^4)) := by
  intro m
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hm0 : 0 < (m:ℝ) :=
    (div_pos hn0 (sq_pos_of_pos ht)).trans_le (Nat.le_ceil _)
  have hm : 0 < m := by exact_mod_cast hm0
  apply (pilot_failure_probability hp he hm ht).trans
  apply mul_le_mul_of_nonneg_left (exp_le_exp.mpr _) (by norm_num)
  rw [neg_div,neg_div,neg_le_neg_iff]
  calc
    _ = ((n:ℝ)/t^2)/(2304*t^2) := by field_simp
    _ ≤ _ := div_le_div_of_nonneg_right (Nat.le_ceil _) (by positivity)

theorem tail_hit_centered_deviation {μ ε t : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Ioc (0:ℝ) (1/2)) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (ht : 128 ≤ t) {y : ℝ} (hy : t-1-3/t ≤ |y|) :
    3*t/4 ≤ |y-(∫ x, x ∂P)| := by
  let _ := hp.1
  let ν := ∫ x, x ∂P
  have hε : ε ∈ Ioc (0:ℝ) 1 := ⟨he.1,he.2.trans (by norm_num)⟩
  have hV := (hp.centered_moments hε).2.1
  rw [integral_sub ((hp.second hε.2).integrable one_le_two) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hV
  have hμa : |μ| ≤ 1 := abs_le.mpr hμ
  have hν : |ν| ≤ 3/2 := by
    have h := abs_add_le (ν-μ) μ
    rw [sub_add_cancel] at h
    have hb := mul_le_mul biasUnit_bounds.2.2.2 he.2 he.1.le zero_le_one
    linarith only [h,hV,hμa,hb]
  have htr := abs_add_le (y-ν) ν
  rw [sub_add_cancel] at htr
  have hdiv : 3/t ≤ 1 := (div_le_one (by linarith : 0 < t)).mpr (by linarith)
  linarith only [hν,htr,hdiv,hy,ht]

end Search
end
end V8.RealModel

