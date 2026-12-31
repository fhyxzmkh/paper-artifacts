import V8Math.OUScalar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem unit_residual {n : ℕ} (x : Fin n → ℝ) : residualMap unitRow x = 0 := by
  funext i
  exact (rowRead_unit i _).symm.trans ((residualMap_spec unitRow).silent x i)

theorem spanAverage_identity {n : ℕ} (F : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) :
    spanAverage unitRow F x = F x := by
  simp only [spanAverage,redraw,unit_residual,add_zero,integral_const,probReal_univ,one_smul]

theorem ouSeen_identity_rows {n : ℕ} (u : Fin n → HeatDatum) (t : ℝ) (x : Fin n → ℝ) :
    ouSeen unitRow u t x = ouScore u t x := by
  funext i
  simp only [ouSeen,spanAverage_identity,ouFieldMass,ouField,pathProjection,unit_residual,
    sub_zero,ouDensity]
  exact mul_div_cancel_left₀ _ (ouValue_pos _ _ _).ne'

def singleHeat (u : HeatDatum) (_ : Fin 1) := u

theorem ouValue_single (u : HeatDatum) (t : ℝ) (x : Fin 1 → ℝ) :
    ouValue (singleHeat u) t x = angleHeat 1 u.f t (x 0) := by
  simp [ouValue_eq,singleHeat]

theorem ouEntropy_single (u : HeatDatum) : ouEntropy unitRow (singleHeat u) = scalarEntropy u := by
  funext t
  simp only [ouEntropy,ouDensity,spanAverage_identity,ouValue_single]
  have hm : Measurable (angleHeat 1 u.f t) :=
    ((angleHeat_cont 1 u.fc u.fb).comp
      (show Continuous (fun x : ℝ => (t,x)) by fun_prop)).measurable
  exact sample_eval standardG (0 : Fin 1)
    (f := fun x => angleHeat 1 u.f t x*Real.log (angleHeat 1 u.f t x)) (hm.mul hm.log)

theorem ouInfo_single (u : HeatDatum) (t : ℝ) :
    ouInformation unitRow (singleHeat u) t = scalarInfo u t := by
  simp only [ouInformation,ouSeen_identity_rows,vectorEnergy_eq,ouValue_single,ouScore_eq,
    singleHeat,Fin.sum_univ_one]
  have hm : Measurable (angleHeat 1 u.f t) :=
    ((angleHeat_cont 1 u.fc u.fb).comp
      (show Continuous (fun x : ℝ => (t,x)) by fun_prop)).measurable
  have hd : Measurable (heatD 1 u t) :=
    ((heatD_cont 1 u).comp (show Continuous (fun x : ℝ => (t,x)) by fun_prop)).measurable
  exact sample_eval standardG (0 : Fin 1)
    (f := fun x => angleHeat 1 u.f t x*heatD 1 u t x^2) (hm.mul (hd.pow_const 2))

theorem scalar_deBruijn (u : HeatDatum) (t : ℝ) :
    HasDerivAt (scalarEntropy u) (-(Real.sin t*Real.cos t)*scalarInfo u t) t := by
  have hh := ou_deBruijn unitRow (singleHeat u) t
  rw [ouEntropy_single,ouInfo_single] at hh
  exact hh

end
end V8.RealModel
