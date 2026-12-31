import V8Math.SignedQuadratic
import V8Math.SignedProductDefect
import V8Math.SignedReference

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 2000000

namespace V8.RealModel
noncomputable section

theorem signed_shift_row_moments (v : Fin 4 → ℝ) (hv : rowRead v v = 1) (i : Fin 4) :
    let U := rowRead (v ∘ i.succAbove)
    (∫ z, U z ^ 2 ∂gaussianRows (Fin 3)) ≤ 1 ∧
      (∫ z, |U z| ∂gaussianRows (Fin 3)) ≤ 1 := by
  intro U
  have hl : MemLp U 2 (gaussianRows (Fin 3)) := rowRead_lp standardG_memLp _
  have he := rowRead_second standardG_memLp (show (∫ x : ℝ, x ∂standardG) = 0 from
    integral_id_gaussianReal) (v ∘ i.succAbove)
  rw [standardG_second,mul_one,← show rowRead (v ∘ i.succAbove) (v ∘ i.succAbove) =
    ∑ j, (v ∘ i.succAbove) j^2 by simp only [rowRead,sq],
    signed_row_inner_rest,hv] at he
  have h₁ : (∫ z, U z^2 ∂gaussianRows (Fin 3)) ≤ 1 :=
    he.trans_le (sub_le_self _ (mul_self_nonneg _))
  have h := integral_cauchy hl.abs (memLp_const (1:ℝ))
  change |∫ z, |U z| * 1 ∂gaussianRows (Fin 3)| ≤
    √(∫ z, |U z|^2 ∂gaussianRows (Fin 3))*√(∫ _ : Fin 3 → ℝ, (1:ℝ)^2 ∂gaussianRows (Fin 3)) at h
  simp only [mul_one,sq_abs,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at h
  rw [abs_of_nonneg (integral_nonneg fun z => abs_nonneg (U z))] at h
  exact ⟨h₁,h.trans ((Real.sqrt_le_sqrt h₁).trans_eq Real.sqrt_one)⟩

theorem signed_other_abs_bounds {h : ℝ → ℝ} (hh : BandShape h) (v : Fin 4 → ℝ)
    (hv : rowRead v v = 1) (i : Fin 4) :
    let G := signedOtherShape h
    let U := rowRead (v ∘ i.succAbove)
    (∫ z, |G z| ∂gaussianRows (Fin 3)) ≤ √3 ∧
      (∫ z, |G z| * |U z| ∂gaussianRows (Fin 3)) ≤ √3 := by
  intro G U
  have hG : MemLp G 2 (gaussianRows (Fin 3)) := signed_otherShape_lp hh
  have hU : MemLp U 2 (gaussianRows (Fin 3)) := rowRead_lp standardG_memLp _
  have h₁ : (∫ z, G z ^ 2 ∂gaussianRows (Fin 3)) ≤ 3 := signed_otherShape_second hh
  have h₂ := (signed_shift_row_moments v hv i).1
  have h3 := integral_cauchy hG.abs (memLp_const (1:ℝ))
  have h4 := integral_cauchy hG.abs hU.abs
  change |∫ z, |G z| * 1 ∂gaussianRows (Fin 3)| ≤
    √(∫ z, |G z|^2 ∂gaussianRows (Fin 3))*√(∫ _ : Fin 3 → ℝ, (1:ℝ)^2 ∂gaussianRows (Fin 3)) at h3
  change |∫ z, |G z| * |U z| ∂gaussianRows (Fin 3)| ≤
    √(∫ z, |G z|^2 ∂gaussianRows (Fin 3))*√(∫ z, |U z|^2 ∂gaussianRows (Fin 3)) at h4
  simp only [mul_one,sq_abs,one_pow,integral_const,probReal_univ,one_smul,Real.sqrt_one] at h3
  rw [abs_of_nonneg (integral_nonneg fun z => abs_nonneg (G z))] at h3
  simp only [sq_abs] at h4
  rw [abs_of_nonneg (integral_nonneg fun z => mul_nonneg (abs_nonneg (G z)) (abs_nonneg (U z)))] at h4
  refine ⟨h3.trans (Real.sqrt_le_sqrt h₁),h4.trans ?_⟩
  exact (mul_le_mul (Real.sqrt_le_sqrt h₁) ((Real.sqrt_le_sqrt h₂).trans_eq Real.sqrt_one)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans_eq (mul_one _)

theorem signed_other_shape_bounded {h : ℝ → ℝ} (hh : BandShape h) :
    UniformBound (signedOtherShape h) := by
  refine ⟨3,by norm_num,fun z => ?_⟩
  unfold signedOtherShape
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  simpa using (Finset.sum_le_sum (s := (Finset.univ : Finset (Fin 3))) (g := fun _ => (1:ℝ))
    (fun j _ => (signed_half_shape hh).bound (z j)))

theorem signed_other_shape_meas {h : ℝ → ℝ} (hh : BandShape h) :
    Measurable (signedOtherShape h) :=
  Finset.measurable_sum _ (fun j _ => (signed_half_shape hh).meas.comp (measurable_pi_apply j))

theorem signed_quadratic_piece_bound {h : ℝ → ℝ} (hh : BandShape h) (a v : Fin 4 → ℝ)
    (hv : rowRead v v = 1) {d p : ℝ} (hp : p ∈ Icc (0:ℝ) (3/4)) (hp' : 0 < p) (i : Fin 4) :
    |∫ z, signedWeightedTotal a v d p z *
      ((h (z i)-signStep (z i))*signedOtherShape h (fun j => z (i.succAbove j)))
        ∂gaussianRows (Fin 4)| ≤
      capBiasUnit*(1-shapeBias h)*√3*(capBiasUnit*√d*|v i|+signedWeightSlope d p*|a i|) := by
  let P := gaussianRows (Fin 3)
  let U := rowRead (v ∘ i.succAbove)
  let D := rowRead (a ∘ i.succAbove)
  let G := signedOtherShape h
  let c := capBiasUnit*√d
  let L := signedWeightSlope d p
  let W := signedWeight d p
  let F := fun q : ℝ × (Fin 3 → ℝ) => (U q.2+v i*q.1)*W (D q.2+a i*q.1)
  let Δ := fun x => h x-signStep x
  let B := fun z => c*|v i|+L*|a i| * |U z|
  have hc : 0 ≤ c := mul_nonneg biasUnit_pos.le (Real.sqrt_nonneg _)
  have hL : 0 ≤ L := by
    unfold L signedWeightSlope
    have he := biasUnit_pos
    have hs : 0 < 1-p := by linarith [hp.2]
    positivity
  have hb : 0 ≤ capBiasUnit*(1-shapeBias h) := by
    have hβ := (abs_le.mp (hh.bias_bound)).2
    exact mul_nonneg biasUnit_pos.le (sub_nonneg.mpr hβ)
  let e := signedCoordinate i
  have he := signed_coordinate_preserving i
  have hsplit (q : ℝ × (Fin 3 → ℝ)) : signedWeightedTotal a v d p (e.symm q) = F q := by
    rcases q with ⟨x,z⟩
    simp only [F,e,signedWeightedTotal,signed_coordinate_row,U,D,W]
    ring
  have hF : Integrable F (standardG.prod P) := by
    have h := he.integrable_comp_of_integrable (signed_weighted_total_integrable (d := d) a v hp)
    change Integrable (fun q => signedWeightedTotal a v d p (e.symm q)) (standardG.prod P) at h
    simpa only [hsplit] using h
  have hUF : MemLp U 2 P := rowRead_lp standardG_memLp _
  have hGF : MemLp G 2 P := signed_otherShape_lp hh
  have mG : Measurable G := signed_other_shape_meas hh
  have bG : UniformBound G := signed_other_shape_bounded hh
  have mΔ : Measurable Δ := hh.meas.sub signStep_meas
  have bΔ : UniformBound Δ := by
    refine ⟨2,by norm_num,fun x => ?_⟩
    exact (abs_sub _ _).trans (by linarith only [hh.bound x,signStep_bound x])
  have hFB : Integrable (fun q : ℝ × (Fin 3 → ℝ) => Δ q.1*G q.2*F q) (standardG.prod P) := by
    have bcΔ : UniformBound (fun q : ℝ × (Fin 3 → ℝ) => Δ q.1) := by
      obtain ⟨M,hM,h⟩ := bΔ
      exact ⟨M,hM,fun q => h q.1⟩
    have bcG : UniformBound (fun q : ℝ × (Fin 3 → ℝ) => G q.2) := by
      obtain ⟨M,hM,h⟩ := bG
      exact ⟨M,hM,fun q => h q.2⟩
    have h := bcΔ.mul_integrable (mΔ.comp measurable_fst)
      (bcG.mul_integrable (mG.comp measurable_snd) hF)
    refine h.congr (ae_of_all _ fun q => ?_)
    dsimp only
    ring
  have hF0 : Integrable (fun z => G z*F (0,z)) P := by
    have mW : Measurable (fun z => W (D z)) := (signedWeight_meas d p).comp (rowRead_meas _)
    have bW : UniformBound (fun z => W (D z)) := ⟨c,hc,fun _ => signedWeight_bound hp _⟩
    have h := bW.mul_integrable mW (hGF.integrable_mul hUF)
    simpa only [F,mul_zero,add_zero,Pi.mul_apply,mul_assoc] using h
  have hGabs : Integrable (fun z => |G z|) P := hGF.abs.integrable (by norm_num)
  have hGU : Integrable (fun z => |G z| * |U z|) P := hGF.abs.integrable_mul hUF.abs
  have hB : Integrable (fun z => |G z| * B z) P := by
    have h := (hGabs.const_mul (c*|v i|)).add (hGU.const_mul (L*|a i|))
    refine h.congr (ae_of_all _ fun z => ?_)
    simp only [Pi.add_apply]
    unfold B
    ring
  have hW (x : ℝ) (z : Fin 3 → ℝ) : |F (x,z)-F (0,z)| ≤ B z*|x|+0*x^2 := by
    simp only [zero_mul,add_zero]
    simpa only [F,mul_zero,add_zero,B,W,c,L] using
      signed_total_shift_change (d := d) (U := U z) (D := D z) (a := a i) (v := v i) (x := x) hp hp'
  have hC : Integrable (fun z => |G z| * (0:ℝ)) P := by simp
  have hb' := signed_defect_product_bound hh F G B (fun _ => 0) hFB hF0 hB hC hW
  simp only [mul_zero,integral_zero,add_zero] at hb'
  have hRewrite :
      (∫ z, signedWeightedTotal a v d p z *
        ((h (z i)-signStep (z i))*G (fun j => z (i.succAbove j))) ∂gaussianRows (Fin 4)) =
      ∫ q, Δ q.1*G q.2*F q ∂(standardG.prod P) := by
    rw [← he.integral_comp' (f := e.symm)]
    apply integral_congr_ae
    apply ae_of_all
    rintro ⟨x,z⟩
    change signedWeightedTotal a v d p (e.symm (x,z)) *
      (Δ (e.symm (x,z) i)*G (fun j => e.symm (x,z) (i.succAbove j))) = Δ x*G z*F (x,z)
    rw [hsplit]
    simp only [e,signed_coordinate_at,signed_coordinate_rest]
    ring
  rw [hRewrite]
  refine hb'.trans ?_
  have hIntB : (∫ z, |G z| * B z ∂P) =
      (c*|v i|)*(∫ z, |G z| ∂P)+(L*|a i|)*(∫ z, |G z| * |U z| ∂P) := by
    have hf (z : Fin 3 → ℝ) : |G z| * B z =
        (c*|v i|)*|G z|+(L*|a i|)*(|G z| * |U z|) := by unfold B; ring
    simp_rw [hf]
    rw [integral_add (hGabs.const_mul _) (hGU.const_mul _),integral_const_mul,integral_const_mul]
  rw [hIntB,mul_assoc (capBiasUnit*(1-shapeBias h))]
  apply mul_le_mul_of_nonneg_left _ hb
  rcases signed_other_abs_bounds hh v hv i with ⟨g₁,g₂⟩
  calc
    _ ≤ (c*|v i|)*√3+(L*|a i|)*√3 :=
      add_le_add (mul_le_mul_of_nonneg_left g₁ (by positivity))
        (mul_le_mul_of_nonneg_left g₂ (by positivity))
    _ = _ := by unfold c L; ring

theorem signed_quadratic_coeff_bound {h : ℝ → ℝ} (hh : BandShape h)
    (a v : Fin 4 → ℝ) (hv : rowRead v v = 1) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (3/4)) (hp' : 0 < p) :
    |∫ z, signedWeightedTotal a v d p z*signedDegree h 2 z ∂gaussianRows (Fin 4)| ≤
      capBiasUnit*(1-shapeBias h)*√3*
        (capBiasUnit*√d*(∑ i, |v i|)+signedWeightSlope d p*(∑ i, |a i|)) := by
  let P := gaussianRows (Fin 4)
  let K := signedWeightedTotal a v d p
  let G := signedOtherShape h
  let Δ := fun x => h x-signStep x
  let b := capBiasUnit*(1-shapeBias h)*√3
  let c := capBiasUnit*√d
  let L := signedWeightSlope d p
  have hK : MemLp K 2 P := signed_weighted_total_lp a v hp
  have hi {g : ℝ → ℝ} (hg : BandShape g) :
      Integrable (fun z => K z*signedDegree g 2 z) P := hK.integrable_mul (signed_degree_lp hg 2)
  have hf (i : Fin 4) : Integrable (fun z => K z*(Δ (z i)*G (fun j => z (i.succAbove j)))) P := by
    have m : Measurable (fun z : Fin 4 → ℝ => G (fun j => z (i.succAbove j))) :=
      (signed_other_shape_meas hh).comp (Measurable.of_eval fun _ => measurable_pi_apply _)
    have hm : Measurable (fun z : Fin 4 → ℝ => Δ (z i)) :=
      (hh.meas.sub signStep_meas).comp (measurable_pi_apply _)
    have hb : UniformBound (fun z : Fin 4 → ℝ => Δ (z i)*G (fun j => z (i.succAbove j))) := by
      obtain ⟨M,hM,hG⟩ := signed_other_shape_bounded hh
      refine ⟨2*M,by positivity,fun z => ?_⟩
      rw [abs_mul]
      have hd : |Δ (z i)| ≤ 2 := (abs_sub _ _).trans (by linarith [hh.bound (z i),signStep_bound (z i)])
      exact mul_le_mul hd (hG _) (abs_nonneg _) (by norm_num)
    exact hb.mul_integrable (hm.mul m) (hK.integrable (by norm_num))
  have hz := signed_second_reference_vanishes a v d p
  change |∫ z, K z*signedDegree h 2 z ∂P| ≤ b*(c*(∑ i, |v i|) + L*(∑ i, |a i|))
  rw [← sub_zero (∫ z, K z*signedDegree h 2 z ∂P),← hz,← integral_sub (hi hh) (hi sign_shape)]
  simp_rw [← mul_sub,signed_degree_two_defect,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hf i)]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsum : (∑ i : Fin 4, b*(c*|v i|+L*|a i|)) ≤ b*(c*(∑ i, |v i|) + L*(∑ i, |a i|)) := by
    simp_rw [mul_add,Finset.sum_add_distrib,← Finset.mul_sum]
    exact le_rfl
  refine (Finset.sum_le_sum (fun i _ => signed_quadratic_piece_bound hh a v hv hp hp' i)).trans ?_
  simpa only [Finset.mul_sum] using hsum

end
end V8.RealModel
