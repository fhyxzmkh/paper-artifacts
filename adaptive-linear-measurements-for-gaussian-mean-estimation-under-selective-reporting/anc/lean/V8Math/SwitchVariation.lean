import V8Math.SwitchCrossing

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gatedScore (d z : ℝ) := gateValue (spareScore z) (splitScore d)
def jumpFirst (z : ℝ) := 2*capBiasUnit+|capScore 2 z|
def jumpSecond (z : ℝ) := capBiasUnit^2+(capBiasUnit+|capScore 2 z|)^2

theorem score_raw (q d z : ℝ) :
    groupT ((q-d)/√2,d/√2,z) = gatedScore d z q := by
  have hu : groupU ((q-d)/√2,d/√2,z) = q/2 := by
    simp only [groupU]
    field_simp
    rw [Real.sq_sqrt (by norm_num)]
    ring
  have he : |q/2| ≤ 1/2 ↔ |q| ≤ 1 := by
    rw [abs_div,abs_of_pos (by norm_num : (0:ℝ)<2),div_le_div_iff_of_pos_right (by norm_num)]
  simp only [groupT,hu,he,gatedScore,gateValue,splitScore,spareScore]

theorem gatedScore_first (d z r x : ℝ) :
    |gatedScore d z (r+x)-gatedScore d z r| ≤
      capBiasUnit*|x|+jumpFirst z*boundaryCount r x := by
  have hp := biasUnit_pos
  have hf (q s : ℝ) : |spareScore z (q+s)-spareScore z q| ≤ pathBill capBiasUnit 0 q s := by
    simpa [pathBill] using spareScore_lip z (q+s) q
  have hg (q s : ℝ) : |splitScore d (q+s)-splitScore d q| ≤ pathBill capBiasUnit 0 q s := by
    simpa [pathBill] using splitScore_lip d (q+s) q
  have hj (q : ℝ) (hq : |q| = 1) : |spareScore z q-splitScore d q| ≤ jumpFirst z := by
    apply (abs_sub _ _).trans
    apply (add_le_add (spareScore_abs z q) (splitScore_abs d q)).trans
    rw [jumpFirst,hq];exact le_of_eq (by ring)
  have hb : 0 ≤ jumpFirst z := by unfold jumpFirst;positivity
  simpa only [gatedScore,pathBill,zero_mul,add_zero] using crossing_path le_rfl hb hf hg hj r x

theorem square_path {f : ℝ → ℝ} {s : ℝ}
    (hl : ∀ x y, |f x-f y| ≤ capBiasUnit*|x-y|)
    (hf : ∀ x, |f x| ≤ capBiasUnit*|x|+s) (r x : ℝ) :
    |f (r+x)^2-f r^2| ≤ pathBill (2*capBiasUnit*s) (capBiasUnit^2) r x := by
  have h := hl (r+x) r
  rw [add_sub_cancel_left] at h
  have hu := (hf (r+x)).trans (add_le_add (mul_le_mul_of_nonneg_left (abs_add_le _ _)
    biasUnit_pos.le) le_rfl)
  have hv := (abs_add_le _ _).trans (add_le_add hu (hf r))
  rw [sq_sub_sq,abs_mul,mul_comm |f (r+x)+f r|]
  apply (mul_le_mul h hv (abs_nonneg _) (mul_nonneg biasUnit_pos.le (abs_nonneg _))).trans
  unfold pathBill
  exact le_of_eq (by ring)

theorem gatedScore_second (d z r x : ℝ) :
    |gatedScore d z (r+x)^2-gatedScore d z r^2| ≤
      pathBill (2*capBiasUnit*|capScore 2 z|) (capBiasUnit^2) r x +
        jumpSecond z * boundaryCount r x := by
  let f := fun q => spareScore z q^2
  let g := fun q => splitScore d q^2
  have he (q : ℝ) : gatedScore d z q^2 = gateValue f g q := by
    unfold gatedScore gateValue
    split <;> rfl
  have h1 := square_path (spareScore_lip z) (spareScore_abs z)
  have h2 := square_path (s := |capScore 2 z|) (splitScore_lip d)
    (fun q => (splitScore_abs d q).trans (le_add_of_nonneg_right (abs_nonneg _)))
  have hj (q : ℝ) (hq : |q| = 1) : |f q-g q| ≤ jumpSecond z := by
    have hu := pow_le_pow_left₀ (abs_nonneg _) (spareScore_abs z q) 2
    have hv := pow_le_pow_left₀ (abs_nonneg _) (splitScore_abs d q) 2
    rw [hq,mul_one,sq_abs] at hu hv
    apply (abs_sub _ _).trans
    unfold f g jumpSecond
    rw [abs_of_nonneg (sq_nonneg _),abs_of_nonneg (sq_nonneg _),add_comm]
    exact add_le_add hv hu
  have h0 : 0 ≤ jumpSecond z := by unfold jumpSecond;positivity
  rw [he,he]
  exact crossing_path (sq_nonneg _) h0 h1 h2 hj r x

end
end V8.RealModel
