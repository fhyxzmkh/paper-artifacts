import V8Math.MillSwitch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

theorem mill_piecewise {P Q : Prop} [Decidable P] [Decidable Q]
    {S S' A A' L M : ℝ} {E : Set ℝ} {y : ℝ} (h : y ∉ E → (P ↔ Q))
    (hm : 0 ≤ M) (hs : P → Q → |S-S'| ≤ L) (ha : |A-A'| ≤ L)
    (h₁ : P → |S-A| ≤ M) (h₂ : Q → |S'-A'| ≤ M) :
    |(if P then S else A)-(if Q then S' else A')| ≤ L+E.indicator (fun _ => M) y := by
  have hh : 0 ≤ E.indicator (fun _ => M) y := by rw [indicator];split <;> linarith
  by_cases hp : P <;> by_cases hq : Q
  · rw [ite_eq_left hp,ite_eq_left hq]
    exact (hs hp hq).trans (le_add_of_nonneg_right hh)
  · have hy : y ∈ E := by by_contra hn;exact hq ((h hn).mp hp)
    rw [ite_eq_left hp,ite_eq_right hq,indicator_of_mem hy]
    exact (abs_sub_le S A A').trans ((add_le_add (h₁ hp) ha).trans_eq (add_comm _ _))
  · have hy : y ∈ E := by by_contra hn;exact hp ((h hn).mpr hq)
    rw [ite_eq_right hp,ite_eq_left hq,indicator_of_mem hy]
    exact (abs_sub_le A A' S').trans (add_le_add ha (by rw [abs_sub_comm];exact h₂ hq))
  rw [ite_eq_right hp,ite_eq_right hq]
  exact ha.trans (le_add_of_nonneg_right hh)

theorem mill_first_motion (t x u y v : ℝ) :
    |millAt t (x,y,v)-millAt t (u,y,v)| ≤ (1/0.038)*|x-u|+
      (millCuts t x u).indicator (fun _ => 2+|millSpare t v|) y := by
  rw [millAt_pair,millAt_pair]
  exact mill_piecewise millCuts_stable (by positivity) (fun _ _ => millSplit_lip _ _ _ _)
    ((millNext_lip t x u y v).trans (mul_le_mul_of_nonneg_right
      (biasUnit_upper.trans (by norm_num)) (abs_nonneg _))) (fun _ => mill_jump _ _ _ _)
    (fun _ => mill_jump _ _ _ _)

theorem mill_square_diff (x y : ℝ) : |x^2-y^2| ≤ |x-y| * (|x|+|y|) := by
  rw [sq_sub_sq,abs_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (abs_add_le _ _) (abs_nonneg _)

theorem mill_jump_second {t x y : ℝ} (hg : millPair t x y ∈ millGate) (v : ℝ) :
    |millSplit t x y^2-millNext t x y v^2| ≤ 3.86^2+(3.86+|millSpare t v|)^2 := by
  apply (abs_sub _ _).trans
  rw [abs_of_nonneg (sq_nonneg (millSplit t x y)),abs_of_nonneg (sq_nonneg _)]
  exact add_le_add (sq_le_sq.mpr ((millSplit_bound hg).trans (le_abs_self _)))
    (sq_le_sq.mpr ((millNext_bound hg v).trans (le_abs_self _)))

theorem mill_second_motion (t x u y v : ℝ) :
    |millAt t (x,y,v)^2-millAt t (u,y,v)^2| ≤
      (2*3.86/0.038)*|x-u|+0.8*|x-u| * (|millNext t x y v|+|millNext t u y v|)+
      (millCuts t x u).indicator (fun _ => 3.86^2+(3.86+|millSpare t v|)^2) y := by
  rw [millAt_pair,millAt_pair,apply_ite (fun a : ℝ => a^2),apply_ite (fun a : ℝ => a^2)]
  apply mill_piecewise millCuts_stable (by positivity) _ _ (fun h => mill_jump_second h v)
    (fun h => mill_jump_second h v)
  · intro hx hu
    apply (mill_square_diff _ _).trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    apply (mul_le_mul (millSplit_lip t x u y) (add_le_add (millSplit_bound hx)
      (millSplit_bound hu)) (by positivity) (by positivity)).trans
    exact le_of_eq (by ring)
  apply (mill_square_diff _ _).trans
  apply le_add_of_nonneg_of_le (by positivity)
  exact mul_le_mul_of_nonneg_right ((millNext_lip _ _ _ _ _).trans
    (mul_le_mul_of_nonneg_right (biasUnit_upper.trans (by norm_num)) (abs_nonneg _))) (by positivity)

end
end V8.RealModel
