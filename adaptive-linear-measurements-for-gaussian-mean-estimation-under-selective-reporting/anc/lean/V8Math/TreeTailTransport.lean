import V8Math.OrderBandLip
import V8Math.TreeTailScale
import Mathlib.MeasureTheory.Measure.Hausdorff

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ENNReal
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel
noncomputable section
namespace Search

def tailIntensity (P : Measure ℝ) (n : ℕ) (y : ℝ) : ℝ := n*P.real (Ioi y)

theorem tailIntensity_pos {P : Measure ℝ} (hP : FullCDF P) {n : ℕ} (hn : 0 < n) (y : ℝ) :
    0 < tailIntensity P n y := by
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  rw [tailIntensity,hP.tail]
  exact mul_pos hn0 (sub_pos.mpr (hP.inside y).2)

theorem tailIntensity_log_strictAnti {P : Measure ℝ} (hP : FullCDF P) {n : ℕ} (hn : 0 < n) :
    StrictAnti (fun y => log (tailIntensity P n y)) := by
  intro x y hxy
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  apply log_lt_log (tailIntensity_pos hP hn y)
  simp only [tailIntensity,hP.tail]
  exact mul_lt_mul_of_pos_left (sub_lt_sub_left (hP.strict hxy) 1) hn0

theorem tailIntensity_log_measurable {P : Measure ℝ} (hP : FullCDF P) (n : ℕ) :
    Measurable (fun y => log (tailIntensity P n y)) := by
  simpa only [tailIntensity,hP.tail] using ((hP.cont.measurable.const_sub 1).const_mul (n:ℝ)).log

theorem tailIntensity_log_distance {P : Measure ℝ} {μ ε t : ℝ} {n : ℕ}
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Icc (0:ℝ) (1/2))
    (hn : 0 < n) (ht : 128 ≤ t) {x y : ℝ} (hx : treeBaseTail t ≤ x) (hxy : x ≤ y) :
    y-x ≤ (6/t)*(log (tailIntensity P n x)-log (tailIntensity P n y)) := by
  let _ := hp.1
  have hfull := hp.full (by linarith [he.2])
  have ht0 : 0 < t := by linarith
  have hn0 : 0 < (n:ℝ) := by exact_mod_cast hn
  have hthird : 3/t ≤ 1 := (div_le_one ht0).mpr (by linarith)
  have hx' : t/2 ≤ x-μ := by dsimp [treeBaseTail] at hx; linarith only [ht,hx,hthird,hμ.2]
  have hu : 0 < P.real (Ioi y) := by rw [hfull.tail]; exact sub_pos.mpr (hfull.inside y).2
  have hv : 0 < P.real (Ioi x) := by rw [hfull.tail]; exact sub_pos.mpr (hfull.inside x).2
  have hU := (band_event he.2 hp (measurableSet_Ioi (a:=y))).2
  rw [real_tail] at hU
  have hg := (band_event he.2 hp (measurableSet_Ioc (a:=x) (b:=y))).1
  have hdiff (M : Measure ℝ) [IsProbabilityMeasure M] :
      M.real (Ioc x y) = M.real (Ioi x)-M.real (Ioi y) := by
    rw [← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi hxy) measurableSet_Ioi]
  rw [hdiff,hdiff,real_tail,real_tail] at hg
  have hd := Ranks.tail_gap_log_distance he ht0 hx' (sub_le_sub_right hxy μ) hu hU hg
  have hlog (z : ℝ) (hz : 0 < P.real (Ioi z)) :
      log (tailIntensity P n z) = log (n:ℝ)+log (P.real (Ioi z)) := by
    rw [tailIntensity,log_mul hn0.ne' hz.ne']
  rw [hlog x hv,hlog y hu]
  convert hd using 1 <;> ring

/-- The inverse log-intensity is Lipschitz on the upper tail. Applying the
one-dimensional Hausdorff measure estimate gives domination of transported length. -/
theorem tailIntensity_log_volume_le {P : Measure ℝ} {μ ε t : ℝ} {n : ℕ}
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Icc (0:ℝ) (1/2))
    (hn : 0 < n) (ht : 128 ≤ t) :
    let f := fun y => log (tailIntensity P n y)
    (volume.restrict (Ici (treeBaseTail t))).map f ≤ ENNReal.ofReal (6/t) • (volume : Measure ℝ) := by
  intro f
  have ht0 : 0 < t := by linarith
  have hfull := hp.full (by linarith [he.2])
  have ha : StrictAnti f := tailIntensity_log_strictAnti hfull hn
  have mf : Measurable f := tailIntensity_log_measurable hfull n
  let g := Function.invFun f
  have hg : Function.LeftInverse g f := Function.leftInverse_invFun ha.injective
  let L := (6/t : ℝ).toNNReal
  have hL : (L:ℝ) = 6/t := Real.coe_toNNReal _ (by positivity)
  have hlip : LipschitzOnWith L g (f '' Ici (treeBaseTail t)) := by
    apply lipschitzOnWith_iff_dist_le_mul.mpr
    rintro _ ⟨x,hx,rfl⟩ _ ⟨y,hy,rfl⟩
    rw [hg x,hg y,Real.dist_eq,Real.dist_eq,hL]
    rcases le_total x y with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h),abs_of_nonneg (sub_nonneg.mpr (ha.antitone h)),neg_sub]
      exact tailIntensity_log_distance hp hμ he hn ht hx h
    · rw [abs_of_nonneg (sub_nonneg.mpr h),abs_of_nonpos (sub_nonpos.mpr (ha.antitone h)),neg_sub]
      exact tailIntensity_log_distance hp hμ he hn ht hy h
  refine Measure.le_iff.mpr fun S mS => ?_
  let T := S ∩ (f '' Ici (treeBaseTail t))
  have hSub : f ⁻¹' S ∩ Ici (treeBaseTail t) ⊆ g '' T := by
    intro y hy
    exact ⟨f y,⟨hy.1,⟨y,hy.2,rfl⟩⟩,hg y⟩
  have hHaus := (hlip.mono (s:=T) inter_subset_right).hausdorffMeasure_image_le (d:=1) zero_le_one
  rw [hausdorffMeasure_real,ENNReal.rpow_one] at hHaus
  rw [Measure.map_apply mf mS,Measure.restrict_apply (mf mS),smul_apply]
  calc
    _ ≤ volume (g '' T) := measure_mono hSub
    _ ≤ (L:ℝ≥0∞)*volume T := hHaus
    _ ≤ (L:ℝ≥0∞)*volume S :=
      mul_le_mul_right (measure_mono (μ:=volume) (inter_subset_left : T ⊆ S)) _
    _ = _ := rfl

end Search
end
end V8.RealModel

