import V8Math.QuadBranches

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical

def quadReduced (j : ℕ) (t w : ℝ) :=
  let r := w-quadOffset t
  if r ∈ millGate then quadOpen j (quadSide w) |w| r
  else quadStay j t r * quadL (quadSide w) |w|

def quadTest (j : ℕ) (t : ℝ) (p : Group3) :=
  millAt t (turnPair p)^j*fullWeight quadFactor (turnPair p)

theorem quad_factor_out (j : ℕ) (t w d : ℝ) :
    (∫ v, quadTest j t (w,d,v) ∂standardG) =
      (∫ v, millAt t (turnPair (w,d,v))^j ∂quadLaw)*quadWeight w d := by
  rw [sign_shape.integral (by norm_num),← integral_mul_const]
  apply integral_congr_ae
  filter_upwards with v
  simp only [quadTest,quadWeight,fullWeight,tripleOuter,pairOuter,quadFactor,turnPair]
  ring

theorem quad_fiber {j : ℕ} (hj : j = 1 ∨ j = 2) {t : ℝ} (ht : |t| ≤ 0.022) (w : ℝ) :
    (∫ d, ∫ v, quadTest j t (w,d,v) ∂standardG ∂standardG) = quadReduced j t w := by
  let _ := quad_prob
  simp_rw [quad_factor_out]
  unfold quadReduced
  dsimp only
  by_cases hg : w-quadOffset t ∈ millGate
  · obtain ⟨hs,hx,hl,hh⟩ := quad_position ht hg
    rw [ite_eq_left hg,← quad_open hj (quad_side w) hs hx.le hl.le hh.le]
    apply integral_congr_ae
    filter_upwards [quad_weight w] with d hd
    simp only [turnPair,millAt_pair,quad_pair,ite_eq_left hg,
      quad_pair_split ht hg,integral_const,probReal_univ,one_smul,hd]
  rw [ite_eq_right hg,← quad_density_mean _ (abs_nonneg _),← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [quad_weight w] with d hd
  simp only [turnPair,millAt_pair,quad_pair,ite_eq_right hg,millNext,quad_stay hj ht,hd]

theorem quad_test_int {j : ℕ} (hj : j = 1 ∨ j = 2) (t : ℝ) :
    Integrable (quadTest j t) groupG := by
  have ha := standardG_memLp
  have hm : MemLp (millAt t) 2 groupG := millRule_lp _
    (ha.comp_measurePreserving measurePreserving_fst)
    (ha.comp_measurePreserving (measurePreserving_fst.comp measurePreserving_snd))
    (ha.comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd))
  have hi : Integrable (fun p => millAt t p^j) groupG := by
    rcases hj with h|h <;> subst j
    · simp only [pow_one]; exact hm.integrable (by norm_num)
    exact hm.integrable_sq
  exact turnPair_preserving.integrable_comp_of_integrable
    ((gain_density_uniform sign_shape mill_band).mul_integrable
      (fullWeight_meas (sign_shape.weightMeas _)) hi)

theorem quad_condition {j : ℕ} (hj : j = 1 ∨ j = 2) {t : ℝ} (ht : |t| ≤ 0.022) :
    (fun w => ∫ p, quadTest j t (w,p) ∂planeG) =ᵐ[standardG] quadReduced j t := by
  filter_upwards [(quad_test_int hj t).prod_right_ae] with w hw
  rw [integral_prod _ hw]
  exact quad_fiber hj ht w

end
end V8.RealModel
