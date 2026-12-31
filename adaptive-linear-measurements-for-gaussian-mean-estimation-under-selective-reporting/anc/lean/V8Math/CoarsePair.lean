import V8Math.CoarseLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem interval_mul {l u v w : ℝ} (hl : 0 ≤ l) (hv : v ∈ Icc l u) (hw : w ∈ Icc l u) :
    v*w ∈ Icc (l^2) (u^2) := by
  rw [sq,sq]
  exact ⟨mul_le_mul hv.1 hw.1 hl (hl.trans hv.1),
    mul_le_mul hv.2 hw.2 (hl.trans hw.1) (hl.trans (hv.1.trans hv.2))⟩

theorem pairMarginal_range {h : ℝ → ℝ} {ε : ℝ} (hh : BandShape h)
    (he : ε ∈ Icc (0:ℝ) 1) (x : ℝ) :
    pairMarginal (shapeWeight ε h) x ∈ Icc ((1-ε)^2) ((1+ε)^2) := by
  let f := fun y => pairRotated (shapeWeight ε h) (x,y)
  have h (y : ℝ) : f y ∈ Icc ((1-ε)^2) ((1+ε)^2) :=
    interval_mul (sub_nonneg.mpr he.2) (hh.range he.1 _) (hh.range he.1 _)
  have hm : Measurable f := by
    have mr := (planeRotate_meas halfNoise halfNoise).comp
      ((measurable_const (a := x)).prodMk (measurable_id (α := ℝ)))
    exact ((hh.weightMeas ε).comp mr.fst).mul ((hh.weightMeas ε).comp mr.snd)
  have hi : Integrable f standardG := by
    apply (integrable_const ((1+ε)^2)).mono' hm.aestronglyMeasurable
    apply ae_of_all
    intro y
    rw [Real.norm_of_nonneg ((sq_nonneg _).trans (h y).1)]
    exact (h y).2
  have h₁ := integral_mono (integrable_const ((1-ε)^2)) hi (fun y => (h y).1)
  have h₂ := integral_mono hi (integrable_const ((1+ε)^2)) (fun y => (h y).2)
  simp only [integral_const,probReal_univ,one_smul] at h₁ h₂
  exact ⟨h₁,h₂⟩

theorem fullWeight_meas {w : ℝ → ℝ} (hw : Measurable w) : Measurable (fullWeight w) :=
  (hw.comp measurable_fst).mul
    ((hw.comp measurable_snd.fst).mul (hw.comp measurable_snd.snd))

theorem fullWeight_range {w : ℝ → ℝ} {ε : ℝ}
    (hw : ∀ x, w x ∈ Icc ((1-ε)^2) ((1+ε)^2)) (p : Group3) :
    fullWeight w p ∈ Icc ((1-ε)^6) ((1+ε)^6) := by
  have hb := interval_mul (sq_nonneg _) (hw p.2.1) (hw p.2.2)
  have h (r : ℝ) : r^6 = r^2*(r^2)^2 := by ring
  rw [h (1-ε),h (1+ε)]
  exact ⟨mul_le_mul (hw p.1).1 hb.1 (sq_nonneg _) ((sq_nonneg _).trans (hw _).1),
    mul_le_mul (hw p.1).2 hb.2 ((sq_nonneg _).trans hb.1) (sq_nonneg _)⟩

theorem fullWeight_mean (w : ℝ → ℝ) :
    (∫ p, fullWeight w p ∂groupG) = (∫ x, w x ∂standardG)^3 := by
  unfold fullWeight tripleOuter
  rw [integral_prod_mul w (pairOuter w w)]
  unfold pairOuter
  rw [integral_prod_mul w w]
  ring

theorem fullWeight_shift {t s : ℝ} (hs : s = -(√2*t)) :
    (∫ p, fullWeight (shiftLikelihood s) p^2 ∂groupG) = Real.exp (6*t^2) := by
  have he (p : Group3) : fullWeight (shiftLikelihood s) p^2 =
      fullWeight (fun x => shiftLikelihood s x*shiftLikelihood s x) p := by
    unfold fullWeight tripleOuter pairOuter
    ring
  simp_rw [he]
  rw [fullWeight_mean,shiftLikelihood_kernel,pow_succ _ 2,sq (Real.exp _),
    ← Real.exp_add,← Real.exp_add]
  congr 1
  rw [hs]
  have hr := Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 2)
  linarith only [congrArg (fun a => a*t^2) hr]

end
end V8.RealModel
