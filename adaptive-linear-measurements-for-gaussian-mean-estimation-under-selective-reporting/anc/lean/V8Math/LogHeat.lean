import V8Math.HeatSlope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def heatLog (a : ℝ) (u : HeatDatum) (t z : ℝ) := Real.log (angleHeat a u.f t z)
def heatD (a : ℝ) (u : HeatDatum) (t z : ℝ) := angleHeat a u.d t z / angleHeat a u.f t z
def heatE (a : ℝ) (u : HeatDatum) (t z : ℝ) := angleHeat a u.e t z / angleHeat a u.f t z

theorem angleHeat_pos (a : ℝ) (u : HeatDatum) (t z : ℝ) : 0 < angleHeat a u.f t z :=
  u.mp.trans_le (angleHeat_lower a u _ _)

theorem heatLog_bound (a : ℝ) (u : HeatDatum) : UniformBound (Function.uncurry (heatLog a u)) :=
  (angleHeat_bound a u.fb).log u.mp (fun p => angleHeat_lower a u p.1 p.2)

theorem heatD_bound (a : ℝ) (u : HeatDatum) : UniformBound (Function.uncurry (heatD a u)) :=
  (angleHeat_bound a u.db).div (g := Function.uncurry (angleHeat a u.f))
    u.mp (fun p => angleHeat_lower a u p.1 p.2)

theorem heatE_bound (a : ℝ) (u : HeatDatum) : UniformBound (Function.uncurry (heatE a u)) :=
  (angleHeat_bound a u.eb).div (g := Function.uncurry (angleHeat a u.f))
    u.mp (fun p => angleHeat_lower a u p.1 p.2)

theorem heatLog_cont (a : ℝ) (u : HeatDatum) : Continuous (Function.uncurry (heatLog a u)) :=
  (angleHeat_cont a u.fc u.fb).log (fun _ => (angleHeat_pos a u _ _).ne')

theorem heatD_cont (a : ℝ) (u : HeatDatum) : Continuous (Function.uncurry (heatD a u)) :=
  (angleHeat_cont a u.dc u.db).div (angleHeat_cont a u.fc u.fb) (fun _ => (angleHeat_pos a u _ _).ne')

theorem heatE_cont (a : ℝ) (u : HeatDatum) : Continuous (Function.uncurry (heatE a u)) :=
  (angleHeat_cont a u.ec u.eb).div (angleHeat_cont a u.fc u.fb) (fun _ => (angleHeat_pos a u _ _).ne')

theorem heatLog_dz (a t z : ℝ) (u : HeatDatum) :
    HasDerivAt (heatLog a u t) (Real.cos t * heatD a u t z) z := by
  have h := (angleHeat_dz a t z u.fc u.dc u.fb u.db u.fd).log (angleHeat_pos a u _ _).ne'
  rw [heatD,← mul_div_assoc]
  exact h

theorem heatLog_dt (a t z : ℝ) (u : HeatDatum) :
    HasDerivAt (fun r => heatLog a u r z)
      (Real.sin t*(Real.cos t*a^2*heatE a u t z-z*heatD a u t z)) t := by
  have h := (angleHeat_dt a t z u).log (angleHeat_pos a u _ _).ne'
  rw [heatE,heatD,← mul_div_assoc,← mul_div_assoc z,← sub_div,← mul_div_assoc]
  exact h

theorem heatD_dz (a t z : ℝ) (u : HeatDatum) :
    HasDerivAt (heatD a u t) (Real.cos t * (heatE a u t z - heatD a u t z^2)) z := by
  have hp := angleHeat_pos a u t z
  have h := (angleHeat_dz a t z u.dc u.ec u.db u.eb u.dd).div
    (angleHeat_dz a t z u.fc u.dc u.fb u.db u.fd) hp.ne'
  convert h using 1
  · rfl
  · unfold heatD heatE
    field_simp

end
end V8.RealModel
