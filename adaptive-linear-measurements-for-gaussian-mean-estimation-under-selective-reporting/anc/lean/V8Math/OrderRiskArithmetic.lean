import V8Math.OrderCoupling

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n : ℕ} {ε t : ℝ}

theorem Zone.inv_rank_variance (z : Zone n ε t) :
    1/((ranks t ε:ℝ)*t^2) ≤ 2*radius ε^2/t^4 := by
  let k : ℝ := ranks t ε
  let A := radius ε
  have hk : 0 < k := z.cut.kp
  have ht := z.tp
  have hA : 0 < A := z.ap
  have hc : t^2/(2*A^2) ≤ k := Nat.le_ceil _
  have hd := (div_le_iff₀ (show 0 < 2*A^2 by positivity)).mp hc
  change 1/(k*t^2) ≤ 2*A^2/t^4
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  calc
    t^4 = t^2*t^2 := by ring
    _ ≤ (k*(2*A^2))*t^2 := mul_le_mul_of_nonneg_right hd (sq_nonneg t)
    _ = _ := by ring

theorem Zone.width_sq_bound (z : Zone n ε t) {B : ℝ} (hB : 0 ≤ B)
    (hw : B ≤ centralWidth (radius ε) t + 1610*radius ε/t^5) :
    B^2 ≤ radius ε^2*(1/t^2-4/t^4+3224/t^6) := by
  let A := radius ε
  let u := 2/t^2-1610/t^4
  have ht := z.tp
  have hu : 0 ≤ u := by
    apply sub_nonneg.mpr
    rw [div_le_div_iff₀ (pow_pos ht 4) (sq_pos_of_pos ht)]
    have hlarge : (1610:ℝ) ≤ 2*t^2 := by nlinarith [z.big]
    nlinarith only [mul_le_mul_of_nonneg_right hlarge (sq_nonneg t)]
  have hup : u ≤ 2/t^2 := sub_le_self _ (by positivity)
  have hupper : B ≤ (A/t)*(1-u) := hw.trans_eq (by
    unfold centralWidth A u
    field_simp
    ring)
  have hu2 : u^2 ≤ 4/t^4 := (pow_le_pow_left₀ hu hup 2).trans_eq (by
    rw [div_pow,← pow_mul]
    norm_num)
  have hquad : (1-u)^2 ≤ 1-4/t^2+3224/t^4 := by
    calc
      _ = 1-2*u+u^2 := by ring
      _ ≤ 1-2*u+4/t^4 := add_le_add le_rfl hu2
      _ = _ := by unfold u; ring
  calc
    B^2 ≤ ((A/t)*(1-u))^2 := pow_le_pow_left₀ hB hupper 2
    _ = (A/t)^2*(1-u)^2 := mul_pow _ _ _
    _ ≤ (A/t)^2*(1-4/t^2+3224/t^4) := mul_le_mul_of_nonneg_left hquad (sq_nonneg _)
    _ = _ := by
      change (A/t)^2*(1-4/t^2+3224/t^4) = A^2*(1/t^2-4/t^4+3224/t^6)
      field_simp

theorem Zone.width_le_main (z : Zone n ε t) {B : ℝ}
    (hw : B ≤ centralWidth (radius ε) t + 1610*radius ε/t^5) :
    B ≤ radius ε/t := by
  let A := radius ε
  have ht := z.tp
  have hA : 0 < A := z.ap
  have hlarge : (1610:ℝ) ≤ 2*t^2 := by nlinarith [z.big]
  calc
    B ≤ A/t-2*A/t^3+1610*A/t^5 := hw.trans_eq (by unfold centralWidth A; ring)
    _ = A/t - A*(2*t^2-1610)/t^5 := by field_simp; ring
    _ ≤ A/t := sub_le_self _ (div_nonneg (mul_nonneg hA.le (sub_nonneg.mpr hlarge)) (by positivity))

theorem Zone.sharp_risk_arithmetic (z : Zone n ε t) {B b V risk C η ξ : ℝ}
    (hC : 0 ≤ C) (hη : 0 < η) (hξ : 0 < ξ)
    (hb : |b| ≤ B) (hw : B ≤ centralWidth (radius ε) t + 1610*radius ε/t^5)
    (hv : V ≤ C/((ranks t ε:ℝ)*t^2))
    (hsharp : t*(B-|b|) ≤ η → V ≤ (1+ξ/4)/((ranks t ε:ℝ)*t^2))
    (hrisk : risk ≤ b^2+V+8*exp (-(ranks t ε:ℝ)/4))
    (hfar : 2*C+3 ≤ η*t^2) (hnear : 18736 ≤ ξ*t^2) :
    risk ≤ radius ε^2*(1/t^2-2/t^4+ξ/t^4) := by
  let A := radius ε
  let k : ℝ := ranks t ε
  have ht := z.tp
  have hk : 0 < k := z.cut.kp
  have hA : 0 < A := z.ap
  have hA1 : A ≤ 1 := by linarith [z.au]
  have hnA : 0 ≤ A^2/t^4 := by positivity
  have hR : risk ≤ b^2+V+6144*A^2/t^6 :=
    hrisk.trans (add_le_add le_rfl z.clipping_remainder)
  have hvar (D : ℝ) (hD : 0 ≤ D) (hV : V ≤ D/(k*t^2)) : V ≤ 2*D*(A^2/t^4) := by
    calc
      V ≤ D/(k*t^2) := hV
      _ = D * (1/(k*t^2)) := by ring
      _ ≤ D * (2*A^2/t^4) := mul_le_mul_of_nonneg_left z.inv_rank_variance hD
      _ = _ := by ring
  by_cases hh : t*(B-|b|) ≤ η
  · have hB := z.width_sq_bound ((abs_nonneg b).trans hb) hw
    have hb2 : b^2 ≤ A^2*(1/t^2-4/t^4+3224/t^6) := (sq_le_sq.mpr
      (by rwa [abs_of_nonneg ((abs_nonneg b).trans hb)] : |b| ≤ |B|)).trans hB
    have hV := hvar (1+ξ/4) (by linarith) (hsharp hh)
    have hrem : 9368*A^2/t^6 ≤ (ξ/2)*(A^2/t^4) := by
      calc
        _ = (9368/t^2)*(A^2/t^4) := by field_simp
        _ ≤ _ := mul_le_mul_of_nonneg_right ((div_le_iff₀ (sq_pos_of_pos ht)).mpr
          (by linarith only [hnear])) hnA
    change risk ≤ A^2*(1/t^2-2/t^4+ξ/t^4)
    calc
      risk ≤ b^2+V+6144*A^2/t^6 := hR
      _ ≤ A^2*(1/t^2-4/t^4+3224/t^6)+2*(1+ξ/4)*(A^2/t^4)+6144*A^2/t^6 :=
        add_le_add (add_le_add hb2 hV) le_rfl
      _ = A^2*(1/t^2-2/t^4+ξ/2/t^4)+9368*A^2/t^6 := by ring
      _ ≤ A^2*(1/t^2-2/t^4+ξ/2/t^4)+(ξ/2)*(A^2/t^4) := add_le_add le_rfl hrem
      _ = _ := by ring
  · have hB := z.width_le_main hw
    have hd : η/t ≤ A/t-|b| := by
      apply (div_le_iff₀ ht).mpr
      have he := mul_le_mul_of_nonneg_right (sub_le_sub_right hB |b|) ht.le
      exact (lt_of_not_ge hh).le.trans (by simpa only [mul_comm] using he)
    have ha2 : A^2 ≤ A := by nlinarith only [mul_nonneg hA.le (sub_nonneg.mpr hA1)]
    have hb2 : b^2 ≤ A^2/t^2-η*A^2/t^2 := by
      have hGain : η*A^2/t^2 ≤ A^2/t^2-b^2 := by
        calc
          _ ≤ η*A/t^2 := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left ha2 hη.le) (sq_nonneg t)
          _ = (η/t)*(A/t) := by field_simp
          _ ≤ (A/t-|b|)*(A/t+|b|) := mul_le_mul hd (le_add_of_nonneg_right (abs_nonneg b))
            (by positivity) ((div_nonneg hη.le ht.le).trans hd)
          _ = _ := by rw [← sq_abs b,← div_pow]; ring
      linarith only [hGain]
    have hV := hvar C hC hv
    have hclip : 6144*A^2/t^6 ≤ A^2/t^4 := by
      calc
        _ = (6144/t^2)*(A^2/t^4) := by field_simp
        _ ≤ 1*(A^2/t^4) := mul_le_mul_of_nonneg_right ((div_le_one (sq_pos_of_pos ht)).mpr
          (by nlinarith [z.big])) hnA
        _ = _ := one_mul _
    have hdrop : (2*C+3)*(A^2/t^4) ≤ η*A^2/t^2 := by
      calc
        _ ≤ (η*t^2)*(A^2/t^4) := mul_le_mul_of_nonneg_right hfar hnA
        _ = _ := by field_simp
    have hBare : risk ≤ A^2*(1/t^2-2/t^4) := by
      calc
        risk ≤ b^2+V+6144*A^2/t^6 := hR
        _ ≤ (A^2/t^2-η*A^2/t^2)+2*C*(A^2/t^4)+A^2/t^4 := add_le_add (add_le_add hb2 hV) hclip
        _ = A^2*(1/t^2-2/t^4)+((2*C+3)*(A^2/t^4)-η*A^2/t^2) := by ring
        _ ≤ _ := add_le_of_nonpos_right (sub_nonpos.mpr hdrop)
    apply hBare.trans
    apply mul_le_mul_of_nonneg_left _ (sq_nonneg A)
    exact le_add_of_nonneg_right (div_nonneg hξ.le (by positivity))

end Ranks
end
end V8.RealModel
