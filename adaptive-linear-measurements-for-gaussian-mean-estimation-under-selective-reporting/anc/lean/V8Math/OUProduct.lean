import V8Math.FrameSmooth
import V8Math.PathProjection

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] (u : I → HeatDatum)

omit [Fintype I] in
theorem identity_column (i : I) : readColumn unitRow i = unitRow i := by
  classical
  funext j
  simp [readColumn,unitRow,eq_comm]

theorem identity_leverage (i : I) : leverage unitRow i = 1 := by
  classical
  simp [leverage,unitRow]

theorem identity_arg (i : I) (x : I → ℝ) : axisArg unitRow i x = x i := by
  rw [axisArg,identity_column,rowRead_unit]

theorem identity_gram (i : I) (p : ℝ × (I → ℝ)) :
    frameGram unitRow u i p = frameD unitRow u i p := by
  classical
  simp only [frameGram,gramEntry,identity_column,rowRead_unit]
  simp [unitRow]

def ouValue (t : ℝ) (x : I → ℝ) := frameProduct unitRow u (t,x)
def ouScore (t : ℝ) (x : I → ℝ) (i : I) := frameD unitRow u i (t,x)
def ouFlux (i : I) (t : ℝ) (x : I → ℝ) := frameFlux unitRow u i (t,x)
def ouSpeed (t : ℝ) (x : I → ℝ) := frameSpeed unitRow u t x
def ouFloor := ∏ i, (u i).m

theorem ouValue_eq (t : ℝ) (x : I → ℝ) :
    ouValue u t x = ∏ i, angleHeat 1 (u i).f t (x i) := by
  simp only [ouValue,frameProduct_eq,identity_leverage,identity_arg,Real.sqrt_one,Real.rpow_one]

theorem ouScore_eq (t : ℝ) (x : I → ℝ) (i : I) :
    ouScore u t x i = heatD 1 (u i) t (x i) := by
  simp only [ouScore,frameD,heatPoint,Function.uncurry_apply_pair,identity_leverage,
    identity_arg,Real.sqrt_one,one_mul]

theorem ouValue_log (t : ℝ) (x : I → ℝ) :
    ouValue u t x = Real.exp (∑ i, heatLog 1 (u i) t (x i)) := by
  simp only [ouValue,frameProduct,frameLog,heatPoint,Function.uncurry_apply_pair,
    identity_leverage,identity_arg,Real.sqrt_one,one_mul]

theorem ouFloor_pos : 0 < ouFloor u := Finset.prod_pos fun i _ => (u i).mp

theorem ouValue_lower (t : ℝ) (x : I → ℝ) : ouFloor u ≤ ouValue u t x := by
  rw [ouValue_eq]
  exact Finset.prod_le_prod₀ (fun i _ => (u i).mp.le)
    (fun i _ => angleHeat_lower 1 (u i) t (x i))

theorem ouValue_pos (t : ℝ) (x : I → ℝ) : 0 < ouValue u t x :=
  (ouFloor_pos u).trans_le (ouValue_lower _ _ _)

theorem ouValue_cont : Continuous (Function.uncurry (ouValue u)) := frameProduct_cont _ _
theorem ouValue_bound : UniformBound (Function.uncurry (ouValue u)) := frameProduct_bound _ _
theorem ouScore_cont (i : I) : Continuous (fun p : ℝ × (I → ℝ) => ouScore u p.1 p.2 i) :=
  frameD_cont _ _ _
theorem ouScore_bound (i : I) : UniformBound (fun p : ℝ × (I → ℝ) => ouScore u p.1 p.2 i) :=
  frameD_bound _ _ _
theorem ouFlux_cont (i : I) : Continuous (Function.uncurry (ouFlux u i)) := frameFlux_cont _ _ _
theorem ouFlux_bound (i : I) : UniformBound (Function.uncurry (ouFlux u i)) := frameFlux_bound _ _ _
theorem ouSpeed_meas (t : ℝ) : Measurable (ouSpeed u t) := frameSpeed_meas _ _ _
theorem ouSpeed_control : ParamControl (gaussianRows I) (ouSpeed u) := frameSpeed_control _ _

theorem ouSpeed_time (t : ℝ) (x : I → ℝ) :
    HasDerivAt (fun a => ouValue u a x) (ouSpeed u t x) t :=
  frameProduct_time unitRow u x t

theorem ouSpeed_sum (t : ℝ) (x : I → ℝ) :
    ouSpeed u t x = Real.sin t*(∑ i, frameBalance unitRow u i (t,x)) := by
  have h := frameSpeed_gap unitRow u x t
  simp only [identity_gram,← sq,sub_self,Finset.sum_const_zero,mul_zero] at h
  exact sub_eq_zero.mp h

theorem ouValue_direction (t : ℝ) (x v : I → ℝ) (s : ℝ) :
    HasDerivAt (fun a : ℝ => ouValue u t (x+a • v))
      (ouValue u t (x+s • v)*(Real.cos t*rowRead (ouScore u t (x+s • v)) v)) s := by
  have hd (i : I) : HasDerivAt (fun a : ℝ => heatLog 1 (u i) t ((x+a • v) i))
      (Real.cos t*(ouScore u t (x+s • v) i*v i)) s := by
    rw [ouScore_eq,← mul_assoc]
    have he : HasDerivAt (fun a : ℝ => (x+a • v) i) (v i) s := by
      simpa only [one_mul,Pi.add_apply,Pi.smul_apply,smul_eq_mul] using (((hasDerivAt_id' s).mul_const (v i)).const_add (x i))
    exact (heatLog_dz _ _ _ _).comp _ he
  simp_rw [ouValue_log]
  have h := (HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun i (a : ℝ) => heatLog 1 (u i) t ((x+a • v) i)) (fun i _ => hd i)).exp
  rw [← Finset.mul_sum] at h
  exact h

end
end V8.RealModel
