import V8Math.RankOnePivot
import V8Math.ScreenGridCutMeans

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel.ScreenGrid
noncomputable section

private theorem lowerConditionalMean_eq_running {f : ℝ → ℝ} {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
     :
    Ranks.lowerConditionalMean f x = runningIntegralMean f x := by
  unfold Ranks.lowerConditionalMean runningIntegralMean
  congr 1
  rw [uniform_interval,Measure.restrict_restrict measurableSet_Iio,
    intervalIntegral.integral_of_le hx.1.le]
  have he : Iio x ∩ Ioc (0:ℝ) 1 = Ioo 0 x := by
    ext z
    constructor
    · rintro ⟨hz,h'⟩
      exact ⟨h'.1,hz⟩
    · intro h'
      exact ⟨h'.2,⟨h'.1,h'.2.le.trans hx.2.le⟩⟩
  rw [he]
  exact setIntegral_congr_set (Ioo_ae_eq_Ioc' (by simp))

def boundedRunningMean (C : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  if x ≤ 0 then C else if x < 1 then Ranks.lowerConditionalMean f x else 0

theorem boundedRunningMean_meas (C : ℝ) {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (boundedRunningMean C f) :=
  Measurable.ite (measurableSet_le measurable_id measurable_const) measurable_const
    (Measurable.ite (measurableSet_lt measurable_id measurable_const)
      (Ranks.lowerConditionalMean_meas mf) measurable_const)

theorem boundedRunningMean_range {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ}
    (hC : ∀ z, f z ∈ Icc 0 C) (x : ℝ) : boundedRunningMean C f x ∈ Icc 0 C := by
  have hC' : 0 ≤ C := (hC 0).1.trans (hC 0).2
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [boundedRunningMean,ite_eq_right hx.1.not_ge,ite_eq_left hx.2]
    refine ⟨div_nonneg (integral_nonneg (fun z => (hC z).1)) hx.1.le,?_⟩
    exact (le_abs_self _).trans (Ranks.lowerConditionalMean_bound (Ioo_subset_Ioc_self hx) mf
      (fun z => (abs_of_nonneg (hC z).1).trans_le (hC z).2))
  · unfold boundedRunningMean
    split_ifs with h h'
    · exact ⟨hC',le_rfl⟩
    · exact (hx ⟨lt_of_not_ge h,h'⟩).elim
    · exact ⟨le_rfl,hC'⟩

theorem boundedRunningMean_antitone {f : ℝ → ℝ} (hf : Antitone f) {C : ℝ}
    (hC : ∀ z, f z ∈ Icc 0 C) : Antitone (boundedRunningMean C f) := by
  intro x y hxy
  by_cases hx : x ≤ 0
  · have hE : boundedRunningMean C f x = C := ite_eq_left hx
    rw [hE]
    exact (boundedRunningMean_range hf.measurable hC y).2
  by_cases hy : 1 ≤ y
  · have hE : boundedRunningMean C f y = 0 := by
      simp only [boundedRunningMean,ite_eq_right (show ¬y ≤ 0 by linarith only [hy]),ite_eq_right hy.not_gt]
    rw [hE]
    exact (boundedRunningMean_range hf.measurable hC x).1
  have hx' : x ∈ Ioo (0:ℝ) 1 := ⟨lt_of_not_ge hx,hxy.trans_lt (lt_of_not_ge hy)⟩
  have hy' : y ∈ Ioo (0:ℝ) 1 := ⟨hx'.1.trans_le hxy,lt_of_not_ge hy⟩
  have hC' (z : ℝ) : |f z| ≤ C := (abs_of_nonneg (hC z).1).trans_le (hC z).2
  have hInt (a b : ℝ) (_ : a ∈ Icc (0:ℝ) 1) (_ : b ∈ Icc (0:ℝ) 1) :
      IntervalIntegrable f volume a b := by
    let _ : IsFiniteMeasure (volume.restrict (uIoc a b)) := Real.isFiniteMeasure_restrict_Ioc _ _
    apply intervalIntegrable_iff.mpr
    exact Integrable.of_bound hf.measurable.aestronglyMeasurable C
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs]; exact hC' z)
  have he (z : ℝ) (hz : z ∈ Ioo (0:ℝ) 1) : boundedRunningMean C f z = runningIntegralMean f z := by
    simp only [boundedRunningMean,ite_eq_right hz.1.not_ge,ite_eq_left hz.2,lowerConditionalMean_eq_running hz]
  rw [he x hx',he y hy']
  exact runningIntegralMean_antitoneOn (hf.antitoneOn _) hInt (Ioo_subset_Ioc_self hx') (Ioo_subset_Ioc_self hy') hxy

def selectionLaw {n : ℕ} (r : Fin (n+1)) : Measure ℝ :=
  (uniformSample (n+1)).map (Ranks.order r)

instance {n : ℕ} (r : Fin (n+1)) : IsProbabilityMeasure (selectionLaw r) :=
  (Measure.isProbabilityMeasure_map_iff (Ranks.order_meas r).aemeasurable).mpr inferInstance

theorem selectionLaw_preserving {n : ℕ} (r : Fin (n+1)) :
    MeasurePreserving (Ranks.order r) (uniformSample (n+1)) (selectionLaw r) :=
  ⟨Ranks.order_meas r,rfl⟩

theorem selectionLaw_survival_pos {n : ℕ} (r : Fin (n+1)) {x : ℝ}
    (hx : x ∈ Ico (0:ℝ) 1) : 0 < (selectionLaw r).real (Ici x) := by
  have e : (selectionLaw r).real (Ici x) =
      (uniformSample (n+1)).real {u : Reports (n+1) | x ≤ Ranks.order r u} := by
    rw [Measure.real_def,selectionLaw,Measure.map_apply (Ranks.order_meas r) measurableSet_Ici]
    rfl
  have hsub : (univ : Set (Fin (n+1))).pi (fun _ => Ici x) ⊆
      {u : Reports (n+1) | x ≤ Ranks.order r u} := fun u hu =>
    (mem_univ_pi.mp hu) (Tuple.sort u r)
  have hprod : (uniformSample (n+1)).real ((univ : Set (Fin (n+1))).pi (fun _ => Ici x)) =
      (1-x)^(n+1) := by
    have hmass : uniformCoin.real (Ici x) = 1-x := by
      rw [← compl_Iio,measureReal_compl measurableSet_Iio,probReal_univ,Ranks.coin_prob (Ico_subset_Icc_self hx)]
    rw [Measure.real_def,uniformSample,Measure.pi_pi,ENNReal.toReal_prod]
    simp [← Measure.real_def,hmass]
  rw [e]
  exact (hprod ▸ pow_pos (sub_pos.mpr hx.2) _).trans_le (measureReal_mono hsub)

def selectedAverageMean {n : ℕ} (r : Fin (n+1)) (C : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  (f x+(r.val:ℝ)*survivalMean (selectionLaw r) (boundedRunningMean C f) x)/((r.val+1:ℕ):ℝ)

theorem selectedAverageMean_antitoneOn {n : ℕ} (r : Fin (n+1)) {f : ℝ → ℝ}
    (hf : Antitone f) {C : ℝ} (hC : ∀ z, f z ∈ Icc 0 C) :
    AntitoneOn (selectedAverageMean r C f) (Ico 0 1) := by
  have hI : Integrable (boundedRunningMean C f) (selectionLaw r) :=
    Integrable.of_bound (boundedRunningMean_meas C hf.measurable).aestronglyMeasurable C
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (boundedRunningMean_range hf.measurable hC z).1]
        exact (boundedRunningMean_range hf.measurable hC z).2)
  have h := survivalMean_antitoneOn (selectionLaw r) (boundedRunningMean_antitone hf hC) hI
  intro x hx y hy hxy
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact add_le_add (hf hxy) (mul_le_mul_of_nonneg_left
    (h (selectionLaw_survival_pos r hx) (selectionLaw_survival_pos r hy) hxy) (by positivity))

end
end V8.RealModel.ScreenGrid
