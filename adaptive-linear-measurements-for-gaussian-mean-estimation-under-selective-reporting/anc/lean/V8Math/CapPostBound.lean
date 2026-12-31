import V8Math.CapPrediction
import V8Math.CapGap
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Real MeasureTheory
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem capPert_nonneg (x : ℝ) : 0 ≤ capPert x := by
  unfold capPert
  positivity

theorem cap_power_price {x : ℝ} (h : 0 < x) (he : x ≤ 0.01) {k : ℕ} (hk : k ≤ 18) :
    (1+capPert x)^k * capPert x ≤ 0.061*x^2 := by
  have h1 : 1 ≤ 1+capPert x := le_add_of_nonneg_right (capPert_nonneg x)
  have hs : x^2 ≤ (0.01:ℝ)^2 := by nlinarith
  have h2 : 0.060094+3.5*x^2 ≤ (0.060444:ℝ) := by linarith
  have h3 : capPert x ≤ 0.060444*0.01^2 :=
    mul_le_mul h2 hs (sq_nonneg _) (by norm_num)
  have h4 := pow_le_pow_left₀ (by linarith : 0 ≤ 1+capPert x)
    (add_le_add_right h3 1) 18
  calc
    _ ≤ (1+0.060444*0.01^2)^18 * (0.060444*x^2) := by
      exact mul_le_mul ((pow_le_pow_right₀ h1 hk).trans h4)
        (mul_le_mul_of_nonneg_right h2 (sq_nonneg x))
        (capPert_nonneg x) (by norm_num)
    _ ≤ _ := by
      rw [← mul_assoc]
      apply mul_le_mul_of_nonneg_right _ (sq_nonneg x)
      norm_num

theorem cap_projected_price {x r l : ℝ} (h : 0 < x) (he : x ≤ 0.01) {p : ℕ}
    (hp : p ≤ 19) (hl : 0 ≤ l) (hl' : l ≤ 1)
    (hr : r ≤ ((p-1:ℕ):ℝ)+l) :
    (1+capPert x)^r - 1 ≤ capExcess p x + 0.061*x^2*l := by
  have h0 := capPert_nonneg x
  have h1 : 1 ≤ 1+capPert x := by linarith
  have hm := Real.rpow_le_rpow_of_exponent_le h1 hr
  rw [Real.rpow_add (by linarith : 0 < 1+capPert x),Real.rpow_natCast] at hm
  have hb := rpow_one_add_le_one_add_mul_self (show -1 ≤ capPert x by linarith) hl hl'
  have hc := mul_le_mul_of_nonneg_left hb
    (pow_nonneg (by linarith : 0 ≤ 1+capPert x) (p-1))
  have hd := mul_le_mul_of_nonneg_right (cap_power_price h he (k:=p-1) (by omega)) hl
  unfold capExcess
  linarith only [hm,hc,hd]

theorem cap_excess_19 {x : ℝ} (h : 0 < x) (he : x ≤ 0.01) {p : ℕ} (hp : p ≤ 19) :
    capExcess p x ≤ 18*(0.061*x^2) := by
  have hu := cap_excess_bound 19 h he
  have hle : capExcess p x ≤ capExcess 19 x := by
    unfold capExcess
    exact sub_le_sub (pow_le_pow_right₀
      (le_add_of_nonneg_right (capPert_nonneg x)) (Nat.sub_le_sub_right hp 1)) le_rfl
  have hd : capExcess 19 0.01 / 0.01^2 ≤ 18*0.061 := by
    norm_num [capExcess,capPert]
  linarith only [hle,hu,mul_le_mul_of_nonneg_right hd (sq_nonneg x)]

theorem cap_predZ {D R A x : ℝ} (hx : 0 < x) (he : x ≤ 0.01)
    (hD : D ≤ 19*(0.061*x^2)) (hR : R ≤ 64*x^4) (hA : A ≤ 81*x^4) :
    predZ x D R A ≤ (1.13*x)^2 := by
  have ht : R/(14*x) ≤ (64/14)*x^3 := by
    rw [div_le_iff₀ (by positivity : 0 < 14*x)]
    linarith only [hR]
  have hx3 := mul_le_mul_of_nonneg_right he (sq_nonneg x)
  have hx4 := mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ hx.le he 2) (sq_nonneg x)
  unfold predZ predX
  rw [div_le_iff₀ (by linarith : 0 < 1-7*x/2)]
  linarith only [hx3,hx4,ht,hR,hD,hA,sq_nonneg x]

theorem cap_predGain_bound {D R A x l v t : ℝ}
    (hx : 0 < x) (he : x ≤ 0.01) {p : ℕ} (hp : p ≤ 19)
    (hl : l ≤ 1) (ht : 1 ≤ t)
    (hD : D ≤ capExcess p x + 0.061*x^2*l)
    (hR : R ≤ 64*x^4) (hA : A ≤ 81*x^4) :
    predGain x v t D R A ≤ capExcess p x + 0.061*x^2*l + 136*x^4 +
      v^2/t * (1.13*x)^2 + (2*v^2+t-1)*(64*x^4) := by
  have hd : D ≤ 19*(0.061*x^2) := by
    linarith only [hD,cap_excess_19 hx he hp,mul_le_mul_of_nonneg_left hl (sq_nonneg x)]
  have hz := cap_predZ hx he hd hR hA
  unfold predGain
  refine add_le_add (add_le_add ?_ ?_) ?_
  · unfold predX
    linarith only [hD,hR,hA]
  · exact mul_le_mul_of_nonneg_left hz (div_nonneg (sq_nonneg _) (by linarith))
  · exact mul_le_mul_of_nonneg_left hR (by nlinarith)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} {D R A : Ω → ℝ}

theorem integral_predGain (x v t : ℝ) (hD : Integrable D P)
    (hR : Integrable R P) (hA : Integrable A P) :
    Integrable (fun z => predGain x v t (D z) (R z) (A z)) P ∧
    (∫ z, predGain x v t (D z) (R z) (A z) ∂P) =
      predGain x v t (∫ z, D z ∂P) (∫ z, R z ∂P) (∫ z, A z ∂P) := by
  have h0 : Integrable (fun z => D z + 25/16*R z) P :=
    hD.add (hR.const_mul (25/16))
  have hi : Integrable (fun z => predX (D z) (R z) (A z)) P :=
    h0.add (hA.const_mul (4/9))
  have hj : Integrable (fun z => predZ x (D z) (R z) (A z)) P :=
    (hi.add (hR.div_const (14*x))).div_const (1-7*x/2)
  have ei : (∫ z, predX (D z) (R z) (A z) ∂P) =
      predX (∫ z, D z ∂P) (∫ z, R z ∂P) (∫ z, A z ∂P) := by
    unfold predX
    rw [integral_add h0 (hA.const_mul _),
      integral_add hD (hR.const_mul _),integral_const_mul,integral_const_mul]
  have ej : (∫ z, predZ x (D z) (R z) (A z) ∂P) =
      predZ x (∫ z, D z ∂P) (∫ z, R z ∂P) (∫ z, A z ∂P) := by
    unfold predZ
    rw [integral_div,integral_add hi (hR.div_const _),ei,integral_div]
  unfold predGain
  have h2 : Integrable (fun z => predX (D z) (R z) (A z) +
      v^2/t * predZ x (D z) (R z) (A z)) P := hi.add (hj.const_mul (v^2/t))
  refine ⟨h2.add (hR.const_mul (2*v^2+t-1)),?_⟩
  rw [integral_add h2 (hR.const_mul _),
    integral_add hi (hj.const_mul _),integral_const_mul,integral_const_mul,ei,ej]

end
end V8.RealModel
