import V8Math.OrderJointDensity
import V8Math.PivotGroupProduct
import V8Math.PivotRankAverage

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 750000

namespace V8.RealModel.Ranks
noncomputable section

variable {n : ℕ}

def lowerConditionalMean (f : ℝ → ℝ) (x : ℝ) :=
  (∫ z in Iio x, f z ∂uniformCoin)/x

theorem lowerConditionalMean_meas {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (lowerConditionalMean f) := by
  unfold lowerConditionalMean
  have hM : Measurable (fun z : ℝ×ℝ =>
      {z : ℝ×ℝ | z.2 < z.1}.indicator (fun w => f w.2) z) :=
    (mf.comp measurable_snd).indicator (measurableSet_lt measurable_snd measurable_fst)
  have he (x : ℝ) :
      (∫ z in Iio x, f z ∂uniformCoin) =
        ∫ z, {z : ℝ×ℝ | z.2 < z.1}.indicator (fun w => f w.2) (x,z) ∂uniformCoin := by
    change _ = ∫ z, (Iio x).indicator f z ∂uniformCoin
    rw [integral_indicator measurableSet_Iio]
  simp_rw [he]
  exact (hM.stronglyMeasurable.integral_prod_right' (ν := uniformCoin)).measurable.div measurable_id

theorem lowerConditionalMean_bound {x C : ℝ} (hx : x ∈ Ioc 0 1)
    {f : ℝ → ℝ} (mf : Measurable f) (hC : ∀ z, |f z| ≤ C) :
    |lowerConditionalMean f x| ≤ C := by
  have hmass := coin_prob (Ioc_subset_Icc_self hx)
  unfold lowerConditionalMean
  rw [abs_div,abs_of_pos hx.1,div_le_iff₀ hx.1]
  have hInt : Integrable (fun z => |f z|) (uniformCoin.restrict (Iio x)) :=
    Integrable.of_bound (continuous_abs.measurable.comp mf).aestronglyMeasurable C (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs,abs_abs]
      exact hC z)
  calc
    _ ≤ ∫ z in Iio x, |f z| ∂uniformCoin := abs_integral_le_integral_abs
    _ ≤ ∫ _ in Iio x, C ∂uniformCoin := integral_mono hInt (integrable_const _) hC
    _ = _ := by rw [setIntegral_const,smul_eq_mul,hmass,mul_comm]

private theorem normalized_bucket_left {x y : ℝ} (hx : x ∈ Ioo 0 1) (hxy : x < y) (hy : y < 1)
    (f : ℝ → ℝ) :
    (∫ z, f z ∂normalizedMeasure (uniformCoin.restrict (bucketCell x y 0))) =
      lowerConditionalMean f x := by
  have hcell := bucketCell_zero x y
  have hmass := bucketCell_mass hx.1.le hxy.le hy.le (0 : Fin 3)
  change uniformCoin.real (bucketCell x y 0) = x at hmass
  rw [normalizedMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    Measure.restrict_apply_univ,← Measure.real_def,hmass,hcell,lowerConditionalMean,div_eq_inv_mul]

private theorem normalized_bucket_right {x y : ℝ} (hx : x ∈ Ioo 0 1) (hxy : x < y) (hy : y < 1)
    {g : ℝ → ℝ} (mg : Measurable g) :
    (∫ z, g (1-z) ∂normalizedMeasure (uniformCoin.restrict (bucketCell x y 2))) =
      lowerConditionalMean g (1-y) := by
  have hcell := bucketCell_two hxy.le
  have hmass := bucketCell_mass hx.1.le hxy.le hy.le (2 : Fin 3)
  change uniformCoin.real (bucketCell x y 2) = 1-y at hmass
  rw [normalizedMeasure,integral_smul_measure,smul_eq_mul,ENNReal.toReal_inv,
    Measure.restrict_apply_univ,← Measure.real_def,hmass,hcell,lowerConditionalMean,div_eq_inv_mul]
  congr 1
  have hp : complement ⁻¹' Iic (1-y) = Ici y := by
    ext z
    simp only [mem_preimage,mem_Iic,mem_Ici,complement]
    constructor <;> intro h <;> linarith
  have hM := complement_law.restrict_preimage (measurableSet_Iic (a := 1-y))
  rw [hp] at hM
  change (∫ z in Ici y, g (complement z) ∂uniformCoin) = ∫ z in Iio (1-y), g z ∂uniformCoin
  have hzero : uniformCoin {1-y} = 0 := by simp [uniformCoin]
  rw [← preserved_integral hM mg,Measure.restrict_congr_set (Iio_ae_eq_Iic' hzero).symm]

private theorem bucket_rect_factor {x y : ℝ} (hx : x ∈ Ioo 0 1) (hxy : x < y) (hy : y < 1)
    (a : Fin n → Fin 3) (A B : ℝ) {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    {C : ℝ} (hF : ∀ z, |f z| ≤ C) (hG : ∀ z, |g z| ≤ C) :
    (∫ u in bucketBox x y a, (A+belowProfileSum f x u)*(B+aboveMirrorProfileSum g y u) ∂uniformSample n)
    = (uniformSample n).real (bucketBox x y a)*
        (A+(bucketNumber a 0:ℝ)*lowerConditionalMean f x)*
        (B+(bucketNumber a 2:ℝ)*lowerConditionalMean g (1-y)) := by
  let Q := fun i : Fin n => uniformCoin.restrict (bucketCell x y (a i))
  let R := fun i => normalizedMeasure (Q i)
  let L := Finset.univ.filter (fun i => a i = 0)
  let U := Finset.univ.filter (fun i => a i = 2)
  have hp (i : Fin n) : Q i univ ≠ 0 := by
    have hm := bucketCell_mass hx.1.le hxy.le hy.le (a i)
    have ht : 0 < ![x,y-x,1-y] (a i) := by
      generalize a i = j
      fin_cases j
      · exact hx.1
      · exact sub_pos.mpr hxy
      · exact sub_pos.mpr hy
    have hp' : 0 < (Q i univ).toReal := by
      unfold Q
      rwa [Measure.restrict_apply_univ,← Measure.real_def,hm]
    exact fun h => by simp [h] at hp'
  let (i : Fin n) : IsProbabilityMeasure (R i) := normalizedMeasure_prob _ (hp i)
  have hLr : Disjoint L U := by
    refine Finset.disjoint_left.mpr fun i hi hj => ?_
    have ha : a i = 0 := (Finset.mem_filter.mp hi).2
    have hb : a i = 2 := (Finset.mem_filter.mp hj).2
    exact (by decide : (0:Fin 3) ≠ 2) (ha.symm.trans hb)
  have hb := pi_normalizedMeasure Q hp
  have hM : (uniformSample n).restrict (bucketBox x y a) = (∏ i, Q i univ) • Measure.pi R := by
    unfold bucketBox uniformSample
    rw [Measure.restrict_pi_pi]
    exact hb
  have hMass : (uniformSample n).real (bucketBox x y a) = (∏ i, Q i univ).toReal := by
    rw [Measure.real_def,← Measure.restrict_apply_univ,hM,smul_apply,smul_eq_mul,measure_univ,mul_one]
  have hSupport : ∀ᵐ u ∂Measure.pi R, ∀ i, u i ∈ bucketCell x y (a i) := by
    apply ae_all_iff.mpr
    intro i
    exact (measurePreserving_eval R i).quasiMeasurePreserving.ae
      (Measure.ae_smul_measure (ae_restrict_mem (bucket_meas x y (measurableSet_singleton (a i)))) _)
  have hNoTies : ∀ᵐ u ∂Measure.pi R, ∀ i, u i ≠ y := by
    apply ae_all_iff.mpr
    intro i
    apply (measurePreserving_eval R i).quasiMeasurePreserving.ae (p := fun z => z ≠ y)
    apply Measure.ae_smul_measure _ _
    have hy' : ∀ᵐ z ∂uniformCoin, z ≠ y := by
      rw [ae_iff]
      simp [uniformCoin]
    exact hy'.filter_mono ae_restrict_le
  have he : (fun u => (A+belowProfileSum f x u)*(B+aboveMirrorProfileSum g y u))
        =ᵐ[Measure.pi R] (fun u => (A+∑ i ∈ L, f (u i))*(B+∑ i ∈ U, g (1-u i))) := by
    filter_upwards [hSupport,hNoTies] with u hu ht
    congr 2
    · unfold belowProfileSum L
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      have hui : bucket x y (u i) = a i := hu i
      rw [← hui]
      exact bucket_is_zero hxy.le
    · unfold aboveMirrorProfileSum U
      rw [← Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter,Finset.mem_univ,true_and]
      have hui : bucket x y (u i) = a i := hu i
      rw [← hui,bucket_is_two hxy.le]
      exact lt_iff_le_and_ne.trans (by simp [Ne.symm (ht i)])
  rw [hM,integral_smul_measure,smul_eq_mul,hMass,integral_congr_ae he]
  have hIntF (i : Fin n) : Integrable f (R i) :=
    Integrable.of_bound mf.aestronglyMeasurable C (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hF z)
  have mG : Measurable (fun z => g (1-z)) := mg.comp (by fun_prop)
  have hIntG (i : Fin n) : Integrable (fun z => g (1-z)) (R i) :=
    Integrable.of_bound mG.aestronglyMeasurable C (ae_of_all _ fun z => by simpa [Real.norm_eq_abs] using hG (1-z))
  rw [pi_disjoint_group_product R L U hLr A B mf mG hIntF hIntG]
  have hfSum : (∑ i ∈ L, ∫ t, f t ∂R i) = (bucketNumber a 0:ℝ)*lowerConditionalMean f x := by
    calc
      _ = ∑ _ ∈ L, lowerConditionalMean f x := Finset.sum_congr rfl fun i hi => by
        have hai : a i = 0 := (Finset.mem_filter.mp hi).2
        unfold R Q
        rw [hai,normalized_bucket_left hx hxy hy]
      _ = _ := by simp [bucketNumber,L]
  have hgSum : (∑ i ∈ U, ∫ t, g (1-t) ∂R i) = (bucketNumber a 2:ℝ)*lowerConditionalMean g (1-y) := by
    calc
      _ = ∑ _ ∈ U, lowerConditionalMean g (1-y) := Finset.sum_congr rfl fun i hi => by
        have hai : a i = 2 := (Finset.mem_filter.mp hi).2
        unfold R Q
        rw [hai,normalized_bucket_right hx hxy hy mg]
      _ = _ := by simp [bucketNumber,U]
  rw [hfSum,hgSum]
  ring


theorem two_count_factor {x y : ℝ} (hx : x ∈ Ioo 0 1) (hxy : x < y) (hy : y < 1)
    (r s : ℕ) (A B : ℝ) {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    {C : ℝ} (hF : ∀ z, |f z| ≤ C) (hG : ∀ z, |g z| ≤ C) :
    let E : Set (Reports n) := {u | below u x = r ∧ below u y = s}
    (∫ u in E, (A+belowProfileSum f x u)*(B+aboveMirrorProfileSum g y u) ∂uniformSample n) =
      (uniformSample n).real E *
        (A+(r:ℝ)*lowerConditionalMean f x)*
        (B+((n-s:ℕ):ℝ)*lowerConditionalMean g (1-y)) := by
  let E : Set (Reports n) := {u | below u x = r ∧ below u y = s}
  let choices := bucketTypes n r s
  let box := bucketBox (n := n) x y
  let L (u : Reports n) := (A+belowProfileSum f x u)*(B+aboveMirrorProfileSum g y u)
  have hleft (i : Fin n) : Measurable (fun u : Reports n => if u i < x then f (u i) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_pi_apply i) (measurable_const (a := x)))
      (mf.comp (measurable_pi_apply i)) measurable_const
  have hright (i : Fin n) : Measurable (fun u : Reports n => if y < u i then g (1-u i) else 0) :=
    Measurable.ite (measurableSet_lt (measurable_const (a := y)) (measurable_pi_apply i))
      (mg.comp (measurable_const.sub (measurable_pi_apply i))) measurable_const
  have mL : Measurable L :=
    (measurable_const.add (Finset.measurable_sum Finset.univ (fun i _ => hleft i))).mul
      (measurable_const.add (Finset.measurable_sum Finset.univ (fun i _ => hright i)))
  have hC0 := (abs_nonneg _).trans (hF 0)
  have hL (u : Reports n) : ‖L u‖ ≤ (|A|+n*C)*(|B|+n*C) := by
    have hB (f : ℝ → ℝ) (hC : ∀ z, |f z| ≤ C) (p : Fin n → Prop) [DecidablePred p] :
        |∑ i, if p i then f (u i) else 0| ≤ (n:ℝ)*C := by
      refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
      calc
        _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => by
          split_ifs
          · exact hC _
          · simpa only [abs_zero] using hC0
        _ = _ := by simp
    rw [Real.norm_eq_abs,show L u =
        (A+belowProfileSum f x u)*(B+aboveMirrorProfileSum g y u) from rfl,abs_mul]
    apply mul_le_mul _ _ (abs_nonneg _) (by positivity)
    · exact (abs_add_le _ _).trans (add_le_add le_rfl (hB f hF (fun i => u i < x)))
    · exact (abs_add_le _ _).trans
        (add_le_add le_rfl (hB (fun z => g (1-z)) (fun z => hG _) (fun i => y < u i)))
  have hI : Integrable L (uniformSample n) :=
    Integrable.of_bound mL.aestronglyMeasurable _ (ae_of_all _ hL)
  have hE : E = ⋃ a ∈ choices, box a := two_count_boxes hxy.le r s
  let c := A+(r:ℝ)*lowerConditionalMean f x
  let d := B+((n-s:ℕ):ℝ)*lowerConditionalMean g (1-y)
  change (∫ u in E, L u ∂uniformSample n) = (uniformSample n).real E*c*d
  rw [hE,integral_biUnion_finset choices (fun a _ => bucketBox_meas x y a)
    (bucketBox_disjoint x y r s) (fun a _ => hI.integrableOn),
    measureReal_biUnion_finset (bucketBox_disjoint x y r s) (fun a _ => bucketBox_meas x y a)]
  rw [Finset.sum_mul,Finset.sum_mul]
  refine Finset.sum_congr rfl fun a ha => ?_
  have hc : bucketNumber a 0 = r ∧ bucketNumber a 0+bucketNumber a 1=s :=
    (Finset.mem_filter.mp ha).2
  have hb := bucketNumber_sum a
  have h₂ : bucketNumber a 2 = n-s := by omega
  unfold L
  rw [bucket_rect_factor hx hxy hy a A B mf mg hF hG,hc.1,h₂]

end
end V8.RealModel.Ranks
