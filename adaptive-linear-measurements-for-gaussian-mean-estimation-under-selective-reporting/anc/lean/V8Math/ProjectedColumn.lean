import V8Math.ProxyAverage
import V8Math.ProxyMatrix

open Real MeasureTheory Set
open scoped Real Classical
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J]

/-- The velocity terms \(U_i\) in the conditional off-diagonal calculation. -/
def projectedOffVelocity (B : J → I → ℝ) (v : ℝ → ℝ) (i : I) (x : I → ℝ) :=
  ∑ j ∈ Finset.univ.erase i, gramEntry B i j * v (x j)

theorem projected_off_velocity_other_coordinates (B : J → I → ℝ) (v : ℝ → ℝ)
    {i : I} {x y : I → ℝ} (h : ∀ j ≠ i, x j = y j) :
    projectedOffVelocity B v i x = projectedOffVelocity B v i y := by
  unfold projectedOffVelocity
  refine Finset.sum_congr rfl fun j hj => ?_
  rw [h j (Finset.mem_erase.mp hj).1]

private def projectedOffCoord (B : J → I → ℝ) (i : I) (j _ : I) :=
  if j = i then 0 else gramEntry B i j

private theorem projected_off_velocity_eq_diagonal (B : J → I → ℝ) (v : ℝ → ℝ) (i : I) :
    projectedOffVelocity B v i = proxyDiagonal (projectedOffCoord B i) v := by
  funext x
  unfold projectedOffVelocity proxyDiagonal
  have he := Finset.sum_erase_add Finset.univ
    (fun j => projectedOffCoord B i j j * v (x j)) (Finset.mem_univ i)
  rw [show projectedOffCoord B i i i * v (x i) = 0 by simp [projectedOffCoord], add_zero] at he
  rw [← he]
  exact Finset.sum_congr rfl fun j hj => by rw [projectedOffCoord, ite_eq_right (Finset.mem_erase.mp hj).1]

variable {P : Measure ℝ} [IsProbabilityMeasure P] {B : J → I → ℝ} {v : ℝ → ℝ}

theorem projected_off_velocity_lp (hv : CenterTerm P v) (i : I) :
    MemLp (projectedOffVelocity B v i) 2 (repetitions I P) := by
  rw [projected_off_velocity_eq_diagonal]
  exact proxy_diag_lp _ hv

/-- The projected velocity excludes coordinate \(i\) and has exactly the stated second moment. -/
theorem projected_off_velocity_second (ho : OrthoRows B) (hv : CenterTerm P v) (i : I) :
    (∫ x, projectedOffVelocity B v i x ^ 2 ∂repetitions I P) =
      leverage B i * (1-leverage B i) * (∫ y, v y^2 ∂P) := by
  simp_rw [projected_off_velocity_eq_diagonal]
  rw [proxy_diag_second _ hv]
  congr 1
  unfold diagonalPrice
  have he := Finset.sum_erase_add Finset.univ
    (fun j => projectedOffCoord B i j j ^ 2) (Finset.mem_univ i)
  rw [show projectedOffCoord B i i i ^ 2 = 0 by simp [projectedOffCoord], add_zero] at he
  rw [← he, ← gram_column_sq ho i]
  exact Finset.sum_congr rfl fun j hj => by rw [projectedOffCoord, ite_eq_right (Finset.mem_erase.mp hj).1]

/-- The error from moving the individual argument \(L+y-p_i s_i\) to the common argument. -/
theorem projected_off_weighted_abs {s : ℝ → ℝ} (ho : OrthoRows B)
    (hv : CenterTerm P v) (hs : CenterTerm P s) :
    (∫ x, ∑ i, leverage B i^2 * (|projectedOffVelocity B v i x| * |s (x i)|)
      ∂repetitions I P) ≤ √((Fintype.card J : ℝ) * (∫ y, v y^2 ∂P) * (∫ y, s y^2 ∂P) *
      (∑ i, leverage B i*(1-leverage B i))) := by
  let V := ∫ y, v y^2 ∂P
  let S := ∫ y, s y^2 ∂P
  let q (i : I) := leverage B i * (1-leverage B i)
  have hV : 0 ≤ V := integral_nonneg fun _ => sq_nonneg _
  have hS : 0 ≤ S := integral_nonneg fun _ => sq_nonneg _
  have hq (i : I) : 0 ≤ q i := mul_nonneg (leverage_range ho i).1
    (sub_nonneg.mpr (leverage_range ho i).2)
  have hLp (i : I) := (projected_off_velocity_lp (B := B) hv i).norm
  have hsLp (i : I) := (proxy_lp hs.lp i).norm
  have hprod (i : I) : Integrable (fun x => |projectedOffVelocity B v i x| * |s (x i)|)
      (repetitions I P) := by
    change Integrable ((fun x : I → ℝ => |projectedOffVelocity B v i x|) * (fun x => |s (x i)|)) _
    simpa only [Real.norm_eq_abs] using (hLp i).integrable_mul (hsLp i)
  have hcoord (i : I) : (∫ x, |projectedOffVelocity B v i x| * |s (x i)| ∂repetitions I P) ≤
      √(q i)*√V*√S := by
    have hh : |∫ x, |projectedOffVelocity B v i x| * |s (x i)| ∂repetitions I P| ≤
        √(∫ x, |projectedOffVelocity B v i x|^2 ∂repetitions I P) *
          √(∫ x, |s (x i)|^2 ∂repetitions I P) := by
      simpa only [Real.norm_eq_abs, Pi.mul_apply] using integral_cauchy (hLp i) (hsLp i)
    rw [abs_of_nonneg (integral_nonneg fun _ => mul_nonneg (abs_nonneg _) (abs_nonneg _))] at hh
    simp_rw [sq_abs] at hh
    rw [projected_off_velocity_second ho hv, proxy_eval P (hs.meas.pow_const 2)] at hh
    change _ ≤ √(q i*V)*√S at hh
    simpa only [sqrt_mul (hq i)] using hh
  have htrace : (∑ i, (leverage B i^2)^2) ≤ (Fintype.card J : ℝ) := by
    rw [← leverage_trace ho]
    refine Finset.sum_le_sum fun i _ => ?_
    obtain ⟨hl, hu⟩ := leverage_range ho i
    have hpp : leverage B i^2 ≤ leverage B i := by
      nlinarith only [mul_nonneg hl (sub_nonneg.mpr hu)]
    exact (pow_le_pow_left₀ (sq_nonneg _) hpp 2).trans hpp
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun i => leverage B i^2) (fun i => √(q i))
  simp_rw [sq_sqrt (hq _)] at hcs
  have hQ : 0 ≤ ∑ i, q i := Finset.sum_nonneg fun i _ => hq i
  have hb : (∑ i, leverage B i^2 * √(q i)) ≤ √((Fintype.card J:ℝ)*(∑ i, q i)) :=
    le_sqrt_of_sq_le (hcs.trans (mul_le_mul_of_nonneg_right htrace hQ))
  calc
    _ = ∑ i, ∫ x, leverage B i^2 * (|projectedOffVelocity B v i x| * |s (x i)|)
        ∂repetitions I P :=
      integral_finsetSum _ (fun i _ => (hprod i).const_mul _)
    _ ≤ ∑ i, leverage B i^2 * (√(q i)*√V*√S) := by
      simp_rw [integral_const_mul]
      exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hcoord i) (sq_nonneg _)
    _ = (∑ i, leverage B i^2*√(q i))*√V*√S := by
      rw [Finset.sum_mul, Finset.sum_mul]
      exact Finset.sum_congr rfl fun _ _ => by ring
    _ ≤ √((Fintype.card J:ℝ)*(∑ i, q i))*√V*√S :=
      mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hb (sqrt_nonneg V)) (sqrt_nonneg S)
    _ = _ := by
      rw [← sqrt_mul (mul_nonneg (Nat.cast_nonneg _) hQ),
        ← sqrt_mul (mul_nonneg (mul_nonneg (Nat.cast_nonneg _) hQ) hV)]
      congr 1
      change ((Fintype.card J:ℝ)*(∑ i, q i))*V*S = (Fintype.card J:ℝ)*V*S*(∑ i, q i)
      ring

end
end V8.RealModel
