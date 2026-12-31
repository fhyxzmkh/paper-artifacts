import V8Math.RowTilt

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open ContinuousLinearMap
variable {α Ω : Type} [MeasurableSpace α] [MeasurableSpace Ω]
    {P : Measure Ω} {Q : Measure α} {T : α → Ω}

def pullL2 (h : MeasurePreserving T Q P) : Lp ℝ 2 P →L[ℝ] Lp ℝ 2 Q :=
  (Lp.compMeasurePreservingₗᵢ ℝ T h).toContinuousLinearMap

theorem pullL2_ae (h : MeasurePreserving T Q P) (f : Lp ℝ 2 P) :
    (fun y => pullL2 h f y) =ᵐ[Q] fun y => f (T y) :=
  Lp.coeFn_compMeasurePreserving f h

theorem pullL2_rep (h : MeasurePreserving T Q P) {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (fun y => pullL2 h (hf.toLp f) y) =ᵐ[Q] fun y => f (T y) :=
  (pullL2_ae h _).trans (h.quasiMeasurePreserving.ae hf.coeFn_toLp)

variable {ι κ : Type} [Fintype ι] [Fintype κ]

theorem gaussianCoord (i : ι) :
    MeasurePreserving (fun y : ι → ℝ => y i) (gaussianRows ι) standardG :=
  measurePreserving_eval (fun _ : ι => standardG) i

theorem pullCoord_tilt (i : ι) (t : ℝ) :
    pullL2 (gaussianCoord i) (tiltVector t) = rowTilt (t • unitRow i) := by
  classical
  apply Lp.ext
  filter_upwards [pullL2_rep (gaussianCoord i) (shiftLikelihood_lp t),
    (rowWeight_lp (t • unitRow i)).coeFn_toLp] with x h1 h2
  rw [tiltVector,rowTilt,h1,h2,rowWeight,rowRead_scale,rowRead_unit]
  have he : ∑ j, (t • unitRow i) j ^ 2 = t ^2 := by
    simp [unitRow]
  rw [he]
  rfl

theorem pullRows_tilt {B : κ → ι → ℝ} (ho : OrthoRows B) (w : κ → ℝ) :
    pullL2 (gaussianRows_preserving ho) (rowTilt w) = rowTilt (rowMix B w) := by
  apply Lp.ext
  filter_upwards [pullL2_rep (gaussianRows_preserving ho) (rowWeight_lp w),
    (rowWeight_lp (rowMix B w)).coeFn_toLp] with x h1 h2
  rw [rowTilt,rowTilt,h1,h2,rowWeight_observe ho]

def coordinateProjection {B : κ → ι → ℝ} (ho : OrthoRows B) (i : ι) :
    LineL2 →L[ℝ] RowsL2 κ :=
  (adjoint (pullL2 (gaussianRows_preserving ho))).comp (pullL2 (gaussianCoord i))

theorem coordinateProjection_tilt {B : κ → ι → ℝ} (ho : OrthoRows B) (i : ι) (t : ℝ) :
    coordinateProjection ho i (tiltVector t) = rowTilt (t • readColumn B i) := by
  apply rowTilt_ext
  intro w
  rw [coordinateProjection,ContinuousLinearMap.comp_apply,adjoint_inner_right,
    pullRows_tilt ho,pullCoord_tilt,rowTilt_inner,rowTilt_inner,
    rowRead_symm _ (t • unitRow i),rowRead_scale,rowRead_unit,
    rowRead_symm _ (t • readColumn B i),rowRead_scale]
  have e : rowMix B w i = rowRead (readColumn B i) w := by
    simp [rowMix,rowRead,readColumn,mul_comm]
  rw [e]

def gramEntry (B : κ → ι → ℝ) (i j : ι) := rowRead (readColumn B i) (readColumn B j)

theorem coordinateProjection_kernel {B : κ → ι → ℝ} (ho : OrthoRows B) (i j : ι) (s t : ℝ) :
    inner ℝ (coordinateProjection ho i (tiltVector s))
      (coordinateProjection ho j (tiltVector t)) = Real.exp (s*(gramEntry B i j*t)) := by
  rw [coordinateProjection_tilt,coordinateProjection_tilt,rowTilt_inner,rowRead_scale,
    rowRead_symm _ (t • readColumn B j),rowRead_scale,rowRead_symm (readColumn B j),gramEntry,
    mul_comm t]

theorem coordinateProjection_series {B : κ → ι → ℝ} (ho : OrthoRows B)
    (i j : ι) {f g : ℝ → ℝ} (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG) :
    HasSum (fun n => gramEntry B i j ^ n * normalCoeff hf n * normalCoeff hg n)
      (inner ℝ (coordinateProjection ho i (hf.toLp f))
        (coordinateProjection ho j (hg.toLp g))) :=
  cross_normal_hasSum (coordinateProjection_kernel ho i j) _ _

end
end V8.RealModel
