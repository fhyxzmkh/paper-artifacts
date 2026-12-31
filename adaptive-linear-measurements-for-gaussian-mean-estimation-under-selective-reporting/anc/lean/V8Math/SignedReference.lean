import V8Math.SignedCoordinate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

theorem signed_pair_law {a v : Fin 4 → ℝ}
    (ha : rowRead a a = 1) (hv : rowRead v v = 1) (hav : rowRead a v = 0) :
    MeasurePreserving (fun z => (rowRead a z,rowRead v z)) (gaussianRows (Fin 4))
      (standardG.prod standardG) := by
  have ha0 : a ≠ 0 := by intro h; simp [h,rowRead] at ha
  have hva : rowRead v a = 0 := (rowRead_symm v a).trans hav
  have ea : normRow a = 1 := by rw [normRow,ha,Real.sqrt_one]
  have ev : normRow v = 1 := by rw [normRow,hv,Real.sqrt_one]
  refine ⟨(rowRead_meas a).prodMk (rowRead_meas v),?_⟩
  rw [orthogonal_pair_law ha0 hva]
  simp [ea,ev,show (fun p : ℝ × ℝ => (p.1,p.2)) = id from rfl,planeG]

theorem signed_total_reference_moments {a v : Fin 4 → ℝ} {d p : ℝ}
    (ha : rowRead a a = 1) (hv : rowRead v v = 1) (hav : rowRead a v = 0)
    (hp : p ∈ Icc (0:ℝ) (1/2)) :
    (∫ z, signedWeightedTotal a v d p z ∂gaussianRows (Fin 4)) = 0 ∧
    (∫ z, signedWeightedTotal a v d p z ^ 2 ∂gaussianRows (Fin 4)) =
      signedWeightVariance d p ∧
    (∫ z, rowRead v z*signedWeight d p (rowRead a z)^2 ∂gaussianRows (Fin 4)) = 0 ∧
    (∫ z, |rowRead v z| * signedWeight d p (rowRead a z)^2 ∂gaussianRows (Fin 4)) =
      capBiasUnit*signedWeightVariance d p := by
  let w := signedWeight d p
  have hm := signedWeight_meas d p
  have e := signed_pair_law ha hv hav
  have hz : (∫ x : ℝ, x ∂standardG) = 0 := integral_id_gaussianReal
  have hs : (∫ x : ℝ, x^2 ∂standardG) = 1 := standardG_second
  have hw : (∫ x : ℝ, w x^2 ∂standardG) = signedWeightVariance d p := signed_weight_second d hp
  have hA := preserved_integral e (hm.comp measurable_fst |>.mul measurable_snd)
  have hB := preserved_integral e ((hm.pow_const (2:ℕ)).comp measurable_fst |>.mul
    (measurable_snd.pow_const (2:ℕ)))
  have hC := preserved_integral e ((hm.pow_const (2:ℕ)).comp measurable_fst |>.mul measurable_snd)
  have hD := preserved_integral e ((hm.pow_const (2:ℕ)).comp measurable_fst |>.mul
    (continuous_abs.measurable.comp measurable_snd))
  simp only [Pi.mul_apply,Function.comp_apply] at hA hB hC hD
  constructor
  · unfold signedWeightedTotal
    simp_rw [mul_comm (rowRead v _)]
    rw [← hA,integral_prod_mul w (fun x : ℝ => x),hz,mul_zero]
  constructor
  · unfold signedWeightedTotal
    simp_rw [mul_pow,mul_comm (rowRead v _ ^ 2)]
    rw [← hB,integral_prod_mul (fun x : ℝ => w x^2) (fun x : ℝ => x^2),hs,mul_one]
    exact hw
  constructor
  · simp_rw [mul_comm (rowRead v _)]
    rw [← hC,integral_prod_mul (fun x : ℝ => w x^2) (fun x : ℝ => x),hz,mul_zero]
  · simp_rw [mul_comm |rowRead v _|]
    rw [← hD,integral_prod_mul (fun x : ℝ => w x^2) (fun x : ℝ => |x|),standardG_abs,mul_comm]
    rw [hw]

theorem signed_weighted_total_lp (a v : Fin 4 → ℝ) {d p : ℝ}
    (hp : p ∈ Icc (0:ℝ) (3/4)) :
    MemLp (signedWeightedTotal a v d p) 2 (gaussianRows (Fin 4)) := by
  have hA := signed_weighted_total_integrable (d := d) a v hp
  have mA : Measurable (signedWeightedTotal a v d p) :=
    (rowRead_meas v).mul ((signedWeight_meas d p).comp (rowRead_meas a))
  have hB : Integrable (fun z => signedWeightedTotal a v d p z ^ 2) (gaussianRows (Fin 4)) := by
    have hW (z : Fin 4 → ℝ) := signedWeight_bound (d := d) hp (rowRead a z)
    have hi := (rowRead_lp standardG_memLp v).integrable_sq.const_mul ((capBiasUnit*√d)^2)
    refine hi.mono' (mA.pow_const (2:ℕ)).aestronglyMeasurable (ae_of_all _ fun z => ?_)
    rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),signedWeightedTotal,mul_pow]
    dsimp
    have hw : signedWeight d p (rowRead a z)^2 ≤ (capBiasUnit*√d)^2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg _) (hW z) 2
    exact (mul_comm _ _).le.trans (mul_le_mul_of_nonneg_right hw (sq_nonneg _))
  exact (memLp_two_iff_integrable_sq hA.aestronglyMeasurable).mpr hB

theorem signed_degree_meas {h : ℝ → ℝ} (hh : BandShape h) (j : ℕ) :
    Measurable (signedDegree h j) := by
  unfold signedDegree signedInteraction
  exact Finset.measurable_sum _ fun S _ =>
    Finset.measurable_prod _ fun i _ => hh.meas.comp (measurable_pi_apply i)

theorem signed_degree_lp {h : ℝ → ℝ} (hh : BandShape h) (j : ℕ) :
    MemLp (signedDegree h j) 2 (gaussianRows (Fin 4)) :=
  MemLp.of_bound (signed_degree_meas hh j).aestronglyMeasurable (Nat.choose 4 j)
    (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact signed_degree_bound hh j z)

theorem signed_expect_degree_expansion {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) {f : (Fin 4 → ℝ) → ℝ} (hf : Integrable f (gaussianRows (Fin 4))) :
    (∫ z, f z ∂SignedGroupLaw ε h) =
      ∑ j ∈ Finset.range 5, ε^j*(∫ z, f z*signedDegree h j z ∂gaussianRows (Fin 4)) := by
  rw [signed_group_integral hh he]
  simp_rw [signed_degree_expansion,Finset.mul_sum,
    show ∀ z j, f z*(ε^j*signedDegree h j z) = ε^j*(f z*signedDegree h j z) from
      fun z j => by ring]
  have hf' (j : ℕ) : Integrable (fun z => f z*signedDegree h j z) (gaussianRows (Fin 4)) := by
    have hb : UniformBound (signedDegree h j) :=
      ⟨Nat.choose 4 j,by positivity,signed_degree_bound hh j⟩
    exact hb.mul_integrable (signed_degree_meas hh j) hf
  rw [integral_finsetSum _ (fun j _ => (hf' j).const_mul _)]
  simp_rw [integral_const_mul]

theorem signed_cauchy_degree {h : ℝ → ℝ} (hh : BandShape h)
    {f : (Fin 4 → ℝ) → ℝ} (hf : MemLp f 2 (gaussianRows (Fin 4))) (j : ℕ) :
    |∫ z, f z*signedDegree h j z ∂gaussianRows (Fin 4)| ≤
      √(∫ z, f z^2 ∂gaussianRows (Fin 4))*√(Nat.choose 4 j) := by
  refine (integral_cauchy hf (signed_degree_lp hh j)).trans ?_
  exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (signed_degree_second hh j)) (Real.sqrt_nonneg _)

end
end V8.RealModel
