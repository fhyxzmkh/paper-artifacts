import V8Math.SignedCoordinate
import V8Math.SignedDerivative
import V8Math.SignedTail

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedHalfShape (h : ℝ → ℝ) (x : ℝ) := (h x+signStep x)/2

theorem signed_half_shape {h : ℝ → ℝ} (hh : BandShape h) : BandShape (signedHalfShape h) := by
  refine ⟨(hh.meas.add signStep_meas).div_const _,fun x => ?_,?_⟩
  · rw [signedHalfShape,abs_div,abs_of_pos (by norm_num : (0:ℝ) < 2),
      div_le_iff₀ (by norm_num : (0:ℝ) < 2),one_mul]
    exact (abs_add_le _ _).trans (by linarith [hh.bound x,signStep_bound x])
  · simp only [signedHalfShape]
    rw [integral_div,integral_add hh.int sign_shape.int,hh.zero,sign_shape.zero,zero_add,zero_div]

def signedOtherShape (h : ℝ → ℝ) (z : Fin 3 → ℝ) := ∑ j, signedHalfShape h (z j)

theorem signed_degree_two_defect (h : ℝ → ℝ) (z : Fin 4 → ℝ) :
    signedDegree h 2 z - signedDegree signStep 2 z =
      ∑ i, (h (z i)-signStep (z i))*signedOtherShape h (fun j => z (i.succAbove j)) := by
  classical
  have hsets : (Finset.univ : Finset (Fin 4)).powersetCard 2 =
      {{0,1},{0,2},{0,3},{1,2},{1,3},{2,3}} := by decide
  have h12 : (1:Fin 4).succAbove (2:Fin 3) = 3 := by decide
  have h22 : (2:Fin 4).succAbove (2:Fin 3) = 3 := by decide
  have h32 : (3:Fin 4).succAbove (2:Fin 3) = 2 := by decide
  simp (disch := decide) [signedDegree,hsets,signedInteraction,signedOtherShape,signedHalfShape,
    Fin.sum_univ_succ,Finset.sum_insert,Finset.prod_insert,h12,h22,h32]
  ring

theorem signed_otherShape_lp {h : ℝ → ℝ} (hh : BandShape h) :
    MemLp (signedOtherShape h) 2 (gaussianRows (Fin 3)) := by
  have hg := signed_half_shape hh
  have hm : Measurable (signedOtherShape h) :=
    Finset.measurable_sum _ (fun j _ => hg.meas.comp (measurable_pi_apply j))
  have hb (z : Fin 3 → ℝ) : |signedOtherShape h z| ≤ 3 := by
    unfold signedOtherShape
    apply (Finset.abs_sum_le_sum_abs _ _).trans
    simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
      Nat.cast_ofNat,mul_one] using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (g := fun _ : Fin 3 => (1:ℝ))
      (fun j _ => hg.bound (z j)))
  exact MemLp.of_bound hm.aestronglyMeasurable 3
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hb z)

theorem signed_otherShape_second {h : ℝ → ℝ} (hh : BandShape h) :
    (∫ z, signedOtherShape h z ^ 2 ∂gaussianRows (Fin 3)) ≤ 3 := by
  let g := signedHalfShape h
  have hg := signed_half_shape hh
  let P := gaussianRows (Fin 3)
  have hlp : MemLp g 2 standardG :=
    MemLp.of_bound hg.meas.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hg.bound x)
  have hsz : (∫ z, g z^2 ∂standardG) ≤ 1 := by
    simpa only [integral_const,probReal_univ,one_smul] using
      integral_mono hlp.integrable_sq (integrable_const (1:ℝ)) (fun z => by
        simpa only [sq_abs,one_pow] using pow_le_pow_left₀ (abs_nonneg _) (hg.bound z) 2)
  have hi (i : Fin 3) : MemLp (fun z : Fin 3 → ℝ => g (z i)) 2 P :=
    hlp.comp_measurePreserving (measurePreserving_eval (fun _ : Fin 3 => standardG) i)
  have hm (i j : Fin 3) :
      Integrable (fun z : Fin 3 → ℝ => g (z i)*g (z j)) P := (hi i).integrable_mul (hi j)
  have eq (i j : Fin 3) :
      (∫ z, g (z i)*g (z j) ∂P) = if i=j then ∫ x, g x^2 ∂standardG else 0 := by
    by_cases h : i=j
    · subst j
      simpa only [P,gaussianRows,ite_true,← sq] using
        sample_eval standardG i (f := fun x => g x^2) (hg.meas.pow_const _)
    · rw [ite_eq_right h]
      have hind := iIndepFun_pi (μ := fun _ : Fin 3 => standardG) (X := fun _ x => g x)
        (fun _ => hg.meas.aemeasurable)
      have hv := (hind.indepFun h).integral_mul_eq_mul_integral
        (hg.meas.comp (measurable_pi_apply i)).aestronglyMeasurable
        (hg.meas.comp (measurable_pi_apply j)).aestronglyMeasurable
      have hz : (∫ x, g x ∂standardG) = 0 := hg.zero
      rw [sample_eval standardG i hg.meas,sample_eval standardG j hg.meas,hz,zero_mul] at hv
      exact hv
  change (∫ z, (∑ j, g (z j))^2 ∂P) ≤ _
  simp_rw [sq,Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => hm i j))]
  have hsum (i : Fin 3) : (∫ z, ∑ j, g (z i)*g (z j) ∂P) = ∫ x, g x^2 ∂standardG := by
    rw [integral_finsetSum _ (fun j _ => hm i j)]
    simp [eq]
  simp_rw [hsum]
  simpa using mul_le_mul_of_nonneg_left hsz (by norm_num : (0:ℝ) ≤ 3)

theorem signed_reference_neg {n : ℕ} :
    MeasurePreserving (MeasurableEquiv.neg (Fin n → ℝ)) (gaussianRows (Fin n)) (gaussianRows (Fin n)) :=
  measurePreserving_pi (fun _ : Fin n => standardG) (fun _ => standardG)
    (f := fun _ => MeasurableEquiv.neg ℝ) (fun _ => standardG_neg_preserve)

theorem signed_reference_odd_zero {n : ℕ} {F : (Fin n → ℝ) → ℝ} (hF : ∀ z, F (-z) = -F z) :
    (∫ z, F z ∂gaussianRows (Fin n)) = 0 := by
  have h := (signed_reference_neg (n := n)).integral_comp' F
  change (∫ z, F (-z) ∂gaussianRows (Fin n)) = _ at h
  simp_rw [hF,integral_neg] at h
  linarith only [h]

theorem signed_degree_sign_neg (j : ℕ) (z : Fin 4 → ℝ) :
    signedDegree signStep j (-z) = (-1:ℝ)^j*signedDegree signStep j z := by
  rw [signedDegree,signedDegree,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro S hS
  have he (i : Fin 4) : signStep ((-z) i) = (-1:ℝ)*signStep (z i) := by
    simp [signStep_odd]
  simp only [signedInteraction,he,Finset.prod_mul_distrib,Finset.prod_const,
    (Finset.mem_powersetCard.mp hS).2]

theorem signed_weight_even (d p x : ℝ) : signedWeight d p (-x) = signedWeight d p x := by
  simp [signedWeight]

theorem signed_weighted_total_odd {n : ℕ} (a v : Fin (n+1) → ℝ) (d p : ℝ)
    (x : Fin (n+1) → ℝ) : signedWeightedTotal a v d p (-x) = -signedWeightedTotal a v d p x := by
  simp [signedWeightedTotal,rowRead,Finset.sum_neg_distrib,signed_weight_even]

theorem signed_second_reference_vanishes (a v : Fin 4 → ℝ) (d p : ℝ) :
    (∫ z, signedWeightedTotal a v d p z*signedDegree signStep 2 z ∂gaussianRows (Fin 4)) = 0 := by
  apply signed_reference_odd_zero
  intro z
  rw [signed_weighted_total_odd,signed_degree_sign_neg]
  norm_num

theorem signed_total_shift_change {d p U D a v x : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4))
    (hp' : 0 < p) :
    |(U+v*x)*signedWeight d p (D+a*x)-U*signedWeight d p D| ≤
      (capBiasUnit*√d*|v|+signedWeightSlope d p*|a| * |U|)*|x| := by
  let w := signedWeight d p
  let c := capBiasUnit*√d
  let L := signedWeightSlope d p
  have hL : 0 ≤ L := by
    unfold L signedWeightSlope
    have hs := biasUnit_pos
    have hp'' : 0 < 1-p := by linarith [hp.2]
    positivity
  have hW : |w (D+a*x)| ≤ c := signedWeight_bound hp _
  have hΔ : |w (D+a*x)-w D| ≤ L*(|a| * |x|) := by
    have h := signedWeight_change (d := d) ⟨hp',hp.2.trans_lt (by norm_num)⟩ (D+a*x) D
    rwa [add_sub_cancel_left,abs_mul] at h
  change |(U+v*x)*w (D+a*x)-U*w D| ≤ (c*|v|+L*|a| * |U|)*|x|
  rw [show (U+v*x)*w (D+a*x)-U*w D = v*x*w (D+a*x)+U*(w (D+a*x)-w D) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (v*x),abs_mul v,abs_mul U]
  calc
    _ ≤ |v| * |x| * c + |U| * (L*(|a| * |x|)) :=
      add_le_add (mul_le_mul_of_nonneg_left hW (by positivity))
        (mul_le_mul_of_nonneg_left hΔ (abs_nonneg _))
    _ = _ := by ring

theorem signed_square_shift_change {d p U D a v x : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4))
    (hp' : 0 < p) :
    |((U+v*x)*signedWeight d p (D+a*x))^2-(U*signedWeight d p D)^2| ≤
      (2*(capBiasUnit*√d)^2*|v| * |U| +
        2*(capBiasUnit*√d)*signedWeightSlope d p*|a| * U^2)*|x| +
      (capBiasUnit*√d)^2*v^2*x^2 := by
  let w := signedWeight d p
  let c := capBiasUnit*√d
  let L := signedWeightSlope d p
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have hL : 0 ≤ L := by
    unfold L signedWeightSlope
    have hs := biasUnit_pos
    have hp'' : 0 < 1-p := by linarith [hp.2]
    positivity
  have hW : |w (D+a*x)| ≤ c := signedWeight_bound hp _
  have hW₀ : |w D| ≤ c := signedWeight_bound hp _
  have hW2 : w (D+a*x)^2 ≤ c^2 := by
    simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) hW 2
  have hΔ : |w (D+a*x)-w D| ≤ L*(|a| * |x|) := by
    have h := signedWeight_change (d := d) ⟨hp',hp.2.trans_lt (by norm_num)⟩ (D+a*x) D
    rwa [add_sub_cancel_left,abs_mul] at h
  have hΔ2 : |w (D+a*x)^2-w D^2| ≤ 2*c*L*|a| * |x| := by
    rw [sq_sub_sq,abs_mul]
    have h := (abs_add_le (w (D+a*x)) (w D)).trans (by linarith only [hW,hW₀] :
      |w (D+a*x)|+|w D| ≤ 2*c)
    calc
      _ ≤ (2*c)*(L*(|a| * |x|)) := mul_le_mul h hΔ (abs_nonneg _) (by positivity)
      _ = _ := by ring
  change |((U+v*x)*w (D+a*x))^2-(U*w D)^2| ≤ _
  rw [show ((U+v*x)*w (D+a*x))^2-(U*w D)^2 =
      (2*U*v*x+(v*x)^2)*w (D+a*x)^2+U^2*(w (D+a*x)^2-w D^2) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul (_+_),abs_mul (U^2),abs_of_nonneg (sq_nonneg U),abs_of_nonneg (sq_nonneg (w (D+a*x)))]
  have hA : |2*U*v*x+(v*x)^2| ≤ 2*|U| * |v| * |x|+v^2*x^2 := by
    apply (abs_add_le _ _).trans
    simp [abs_mul,mul_pow]
  calc
    _ ≤ (2*|U| * |v| * |x|+v^2*x^2)*c^2+U^2*(2*c*L*|a| * |x|) :=
      add_le_add (mul_le_mul hA hW2 (sq_nonneg _) (by positivity))
        (mul_le_mul_of_nonneg_left hΔ2 (sq_nonneg _))
    _ = _ := by ring


end
end V8.RealModel
