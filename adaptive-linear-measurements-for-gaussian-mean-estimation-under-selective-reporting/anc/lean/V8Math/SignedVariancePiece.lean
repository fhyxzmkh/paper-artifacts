import V8Math.SignedQuadBound
import V8Math.SignedFirstScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem signed_variance_first_reference_vanishes (a v : Fin 4 → ℝ) (d p : ℝ) :
    (∫ z, signedWeightedTotal a v d p z^2*signedDegree signStep 1 z ∂gaussianRows (Fin 4)) = 0 := by
  apply signed_reference_odd_zero
  intro z
  rw [signed_weighted_total_odd,signed_degree_sign_neg,neg_sq]
  norm_num

theorem signed_variance_piece_bound {h : ℝ → ℝ} (hh : BandShape h) (a v : Fin 4 → ℝ)
    (hv : rowRead v v = 1) {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (hp' : 0 < p) (i : Fin 4) :
    |∫ z, signedWeightedTotal a v d p z^2*(h (z i)-signStep (z i))
        ∂gaussianRows (Fin 4)| ≤
      capBiasUnit*(1-shapeBias h)*
        (2*(capBiasUnit*√d)^2*|v i|+2*(capBiasUnit*√d)*signedWeightSlope d p*|a i|) +
      (∫ x, x^2*|h x-signStep x| ∂standardG)*((capBiasUnit*√d)^2*v i^2) := by
  let P := gaussianRows (Fin 3)
  let U := rowRead (v ∘ i.succAbove)
  let D := rowRead (a ∘ i.succAbove)
  let c := capBiasUnit*√d
  let L := signedWeightSlope d p
  let W := signedWeight d p
  let F := fun q : ℝ × (Fin 3 → ℝ) => ((U q.2+v i*q.1)*W (D q.2+a i*q.1))^2
  let Δ := fun x => h x-signStep x
  let B := fun z => 2*c^2*|v i| * |U z|+2*c*L*|a i| * U z^2
  let C := c^2*v i^2
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have hL : 0 ≤ L := by
    unfold L signedWeightSlope
    have he := biasUnit_pos
    have hs : 0 < 1-p := by linarith [hp.2]
    positivity
  have hb : 0 ≤ capBiasUnit*(1-shapeBias h) := by
    exact mul_nonneg biasUnit_pos.le (sub_nonneg.mpr (abs_le.mp hh.bias_bound).2)
  let e := signedCoordinate i
  have he := signed_coordinate_preserving i
  have hsplit (q : ℝ × (Fin 3 → ℝ)) : signedWeightedTotal a v d p (e.symm q)^2 = F q := by
    rcases q with ⟨x,z⟩
    simp only [F,e,signedWeightedTotal,signed_coordinate_row,U,D,W]
    ring
  have hF : Integrable F (standardG.prod P) := by
    have h := he.integrable_comp_of_integrable (signed_weighted_total_lp (d := d) a v hp).integrable_sq
    change Integrable (fun q => signedWeightedTotal a v d p (e.symm q)^2) (standardG.prod P) at h
    simpa only [hsplit] using h
  have hUF : MemLp U 2 P := rowRead_lp standardG_memLp _
  have mΔ : Measurable Δ := hh.meas.sub signStep_meas
  have bΔ : UniformBound (fun q : ℝ × (Fin 3 → ℝ) => Δ q.1) :=
    ⟨2,by norm_num,fun q => (abs_sub _ _).trans (by linarith [hh.bound q.1,signStep_bound q.1])⟩
  have hFB : Integrable (fun q : ℝ × (Fin 3 → ℝ) => Δ q.1*(1:ℝ)*F q) (standardG.prod P) := by
    simp only [mul_one]
    simpa only [mul_comm] using bΔ.mul_integrable (mΔ.comp measurable_fst) hF
  have hF0 : Integrable (fun z => (1:ℝ)*F (0,z)) P := by
    have mW : Measurable (fun z => W (D z)^2) :=
      ((signedWeight_meas d p).comp (rowRead_meas _)).pow_const _
    have bW : UniformBound (fun z => W (D z)^2) := by
      refine ⟨c^2,sq_nonneg _,fun z => ?_⟩
      rw [abs_of_nonneg (sq_nonneg _)]
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (signedWeight_bound (d := d) hp (D z)) 2
    simpa only [F,mul_zero,add_zero,mul_pow,one_mul] using
      bW.mul_integrable mW hUF.integrable_sq
  have hUabs : Integrable (fun z => |U z|) P := hUF.abs.integrable (by norm_num)
  have hB : Integrable (fun z => |(1:ℝ)| * B z) P := by
    simp only [abs_one,one_mul,B]
    exact (hUabs.const_mul _).add (hUF.integrable_sq.const_mul _)
  have hC : Integrable (fun _ => |(1:ℝ)| * C) P := integrable_const _
  have hW (x : ℝ) (z : Fin 3 → ℝ) : |F (x,z)-F (0,z)| ≤ B z*|x|+C*x^2 := by
    simpa only [F,mul_zero,add_zero,B,W,c,L,C] using
      signed_square_shift_change (d := d) (U := U z) (D := D z) (a := a i) (v := v i) (x := x) hp hp'
  have hb' := signed_defect_product_bound hh F (fun _ => 1) B (fun _ => C) hFB hF0 hB hC hW
  simp only [mul_one,abs_one,one_mul,integral_const,probReal_univ,one_smul] at hb'
  have hRewrite :
      (∫ z, signedWeightedTotal a v d p z^2 * Δ (z i) ∂gaussianRows (Fin 4)) =
      ∫ q, Δ q.1*F q ∂(standardG.prod P) := by
    rw [← he.integral_comp' (f := e.symm)]
    apply integral_congr_ae
    apply ae_of_all
    rintro ⟨x,z⟩
    change signedWeightedTotal a v d p (e.symm (x,z))^2 * Δ (e.symm (x,z) i) = Δ x*F (x,z)
    rw [hsplit]
    simp only [e,signed_coordinate_at]
    ring
  rw [hRewrite]
  refine hb'.trans ?_
  have hi : (∫ z, B z ∂P) ≤ 2*c^2*|v i|+2*c*L*|a i| := by
    rcases signed_shift_row_moments v hv i with ⟨hu₂,hu₁⟩
    unfold B
    rw [integral_add (hUabs.const_mul _) (hUF.integrable_sq.const_mul _),
      integral_const_mul,integral_const_mul]
    simpa only [mul_one] using add_le_add
      (mul_le_mul_of_nonneg_left hu₁ (by positivity : 0 ≤ 2*c^2*|v i|))
      (mul_le_mul_of_nonneg_left hu₂ (by positivity : 0 ≤ 2*c*L*|a i|))
  exact add_le_add (mul_le_mul_of_nonneg_left hi hb) le_rfl

theorem signed_variance_first_bound {h : ℝ → ℝ} (hh : BandShape h) (a v : Fin 4 → ℝ)
    (hv : rowRead v v = 1) {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (hp' : 0 < p) :
    |∫ z, signedWeightedTotal a v d p z^2*signedDegree h 1 z ∂gaussianRows (Fin 4)| ≤
      capBiasUnit*(1-shapeBias h)*
        (2*(capBiasUnit*√d)^2*(∑ i, |v i|) +
          2*(capBiasUnit*√d)*signedWeightSlope d p*(∑ i, |a i|) + 4*(capBiasUnit*√d)^2) +
      (capBiasUnit*√d)^2*0.000134 := by
  let P := gaussianRows (Fin 4)
  let K := signedWeightedTotal a v d p
  let Δ := fun x => h x-signStep x
  let b := capBiasUnit*(1-shapeBias h)
  let c := capBiasUnit*√d
  let L := signedWeightSlope d p
  let T := ∫ x, x^2*|h x-signStep x| ∂standardG
  have hK : Integrable (fun z => K z^2) P := (signed_weighted_total_lp a v hp).integrable_sq
  have hi {g : ℝ → ℝ} (hg : BandShape g) :
      Integrable (fun z => K z^2*signedDegree g 1 z) P := by
    have hb : UniformBound (signedDegree g 1) :=
      ⟨Nat.choose 4 1,by positivity,signed_degree_bound hg 1⟩
    exact hb.mul_integrable (signed_degree_meas hg 1) hK
  have hf (i : Fin 4) : Integrable (fun z => K z^2*Δ (z i)) P := by
    have hm : Measurable (fun z : Fin 4 → ℝ => Δ (z i)) :=
      (hh.meas.sub signStep_meas).comp (measurable_pi_apply _)
    have hb : UniformBound (fun z : Fin 4 → ℝ => Δ (z i)) :=
      ⟨2,by norm_num,fun z => (abs_sub _ _).trans (by linarith [hh.bound (z i),signStep_bound (z i)])⟩
    exact hb.mul_integrable hm hK
  have hz := signed_variance_first_reference_vanishes a v d p
  change |∫ z, K z^2*signedDegree h 1 z ∂P| ≤
    b*(2*c^2*(∑ i, |v i|)+2*c*L*(∑ i, |a i|)+4*c^2)+c^2*0.000134
  rw [← sub_zero (∫ z, K z^2*signedDegree h 1 z ∂P),← hz,← integral_sub (hi hh) (hi sign_shape)]
  simp_rw [← mul_sub,signed_degree_one,← Finset.sum_sub_distrib,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine (Finset.sum_le_sum (fun i _ => signed_variance_piece_bound hh a v hv hp hp' i)).trans ?_
  change (∑ i : Fin 4, (b*(2*c^2*|v i|+2*c*L*|a i|)+T*(c^2*v i^2))) ≤ _
  have hv' : (∑ i, v i^2) = 1 := by simpa only [rowRead,sq] using hv
  simp_rw [mul_add,Finset.sum_add_distrib,← Finset.mul_sum,hv',mul_one]
  have ht : T ≤ 4*b+0.000134 := by
    have h := signed_delta_second_cutoff hh
    unfold T b
    linarith only [h]
  have hc := mul_le_mul_of_nonneg_right ht (sq_nonneg c)
  nlinarith only [hc]

end
end V8.RealModel
