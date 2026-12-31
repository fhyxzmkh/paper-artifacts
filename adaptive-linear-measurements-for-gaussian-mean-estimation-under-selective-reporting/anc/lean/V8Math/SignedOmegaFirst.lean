import V8Math.SignedQuadratic
import V8Math.SignedProductDefect
import V8Math.SignedFirstScalar
import V8Math.SignedReference

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem signed_omega_piece_bound {h : ℝ → ℝ} (hh : BandShape h) (a : Fin 4 → ℝ)
    {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (hp' : 0 < p) (i : Fin 4) :
    |∫ z, signedWeight d p (rowRead a z)*(h (z i)-signStep (z i)) ∂gaussianRows (Fin 4)| ≤
      capBiasUnit*(1-shapeBias h)*signedWeightSlope d p*|a i| := by
  let P := gaussianRows (Fin 3)
  let D := rowRead (a ∘ i.succAbove)
  let F := fun q : ℝ × (Fin 3 → ℝ) => signedWeight d p (D q.2+a i*q.1)
  let Δ := fun x => h x-signStep x
  let B := signedWeightSlope d p*|a i|
  let c := capBiasUnit*√d
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  let e := signedCoordinate i
  have he := signed_coordinate_preserving i
  have hm : Measurable F :=
    (signedWeight_meas d p).comp
      (((rowRead_meas _).comp measurable_snd).add (measurable_fst.const_mul _))
  have hF : Integrable F (standardG.prod P) := by
    refine Integrable.of_bound hm.aestronglyMeasurable c (ae_of_all _ fun q => ?_)
    rw [Real.norm_eq_abs]
    exact signedWeight_bound hp _
  have mΔ : Measurable Δ := hh.meas.sub signStep_meas
  have bΔ : UniformBound (fun q : ℝ × (Fin 3 → ℝ) => Δ q.1) :=
    ⟨2,by norm_num,fun q => (abs_sub _ _).trans (by linarith [hh.bound q.1,signStep_bound q.1])⟩
  have hFB : Integrable (fun q : ℝ × (Fin 3 → ℝ) => Δ q.1*(1:ℝ)*F q) (standardG.prod P) := by
    simp only [mul_one]
    simpa only [mul_comm] using bΔ.mul_integrable (mΔ.comp measurable_fst) hF
  have hF0 : Integrable (fun z => (1:ℝ)*F (0,z)) P := by
    have hm₀ : Measurable (fun z => F (0,z)) := hm.comp (measurable_const.prodMk measurable_id)
    simp only [one_mul]
    refine Integrable.of_bound hm₀.aestronglyMeasurable c (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact signedWeight_bound hp _
  have hB : Integrable (fun _ => |(1:ℝ)| * B) P := integrable_const _
  have hC : Integrable (fun _ => |(1:ℝ)| * (0:ℝ)) P := integrable_const _
  have hW (x : ℝ) (z : Fin 3 → ℝ) : |F (x,z)-F (0,z)| ≤ B*|x|+0*x^2 := by
    have h := signedWeight_change (d := d) ⟨hp',hp.2.trans_lt (by norm_num)⟩ (D z+a i*x) (D z)
    simpa only [add_sub_cancel_left,abs_mul,F,mul_zero,zero_mul,add_zero,B,mul_assoc] using h
  have hb' := signed_defect_product_bound hh F (fun _ => 1) (fun _ => B) (fun _ => 0) hFB hF0 hB hC hW
  simp only [mul_one,abs_one,one_mul,integral_const,probReal_univ,one_smul,add_zero,mul_zero] at hb'
  have hRewrite :
      (∫ z, signedWeight d p (rowRead a z)*Δ (z i) ∂gaussianRows (Fin 4)) =
      ∫ q, Δ q.1*F q ∂(standardG.prod P) := by
    rw [← he.integral_comp' (f := e.symm)]
    apply integral_congr_ae
    apply ae_of_all
    rintro ⟨x,z⟩
    change signedWeight d p (rowRead a (e.symm (x,z)))*Δ (e.symm (x,z) i) = Δ x*F (x,z)
    simp only [e,signed_coordinate_at,signed_coordinate_row,F,D]
    rw [add_comm (a i*x),mul_comm]
  rw [hRewrite]
  exact hb'.trans_eq (by unfold B; ring)

theorem signed_omega_first_bound {h : ℝ → ℝ} (hh : BandShape h) (a : Fin 4 → ℝ)
    {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (hp' : 0 < p) :
    |∫ z, signedWeight d p (rowRead a z)*signedDegree h 1 z ∂gaussianRows (Fin 4)| ≤
      capBiasUnit*(1-shapeBias h)*signedWeightSlope d p*(∑ i, |a i|) := by
  let w := fun z => signedWeight d p (rowRead a z)
  let Δ := fun x => h x-signStep x
  let P := gaussianRows (Fin 4)
  have hw : Integrable w P := by
    refine Integrable.of_bound
      ((signedWeight_meas d p).comp (rowRead_meas a)).aestronglyMeasurable
      (capBiasUnit*√d) (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs]
    exact signedWeight_bound hp _
  have hz : (∫ z, w z*signedDegree signStep 1 z ∂P) = 0 := by
    apply signed_reference_odd_zero
    intro z
    have he : rowRead a (-z) = -rowRead a z := by simp [rowRead,Finset.sum_neg_distrib]
    simp only [w,he,signed_weight_even,signed_degree_sign_neg,pow_one,neg_one_mul,mul_neg]
  have hi {g : ℝ → ℝ} (hg : BandShape g) :
      Integrable (fun z => w z*signedDegree g 1 z) P := by
    have hb : UniformBound (signedDegree g 1) :=
      ⟨Nat.choose 4 1,by positivity,signed_degree_bound hg 1⟩
    exact hb.mul_integrable (signed_degree_meas hg 1) hw
  have hf (i : Fin 4) : Integrable (fun z => w z*Δ (z i)) P := by
    have hm : Measurable (fun z : Fin 4 → ℝ => Δ (z i)) :=
      (hh.meas.sub signStep_meas).comp (measurable_pi_apply _)
    have hb : UniformBound (fun z : Fin 4 → ℝ => Δ (z i)) :=
      ⟨2,by norm_num,fun z => (abs_sub _ _).trans (by linarith [hh.bound (z i),signStep_bound (z i)])⟩
    exact hb.mul_integrable hm hw
  change |∫ z, w z*signedDegree h 1 z ∂P| ≤ _
  rw [← sub_zero (∫ z, w z*signedDegree h 1 z ∂P),← hz,← integral_sub (hi hh) (hi sign_shape)]
  simp_rw [← mul_sub,signed_degree_one,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun i _ => signed_omega_piece_bound hh a hp hp' i)

end
end V8.RealModel
