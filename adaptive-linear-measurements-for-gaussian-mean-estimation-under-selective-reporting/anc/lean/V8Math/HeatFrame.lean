import V8Math.GramGap
import V8Math.LogHeat

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] (B : κ → ι → ℝ) (u : ι → HeatDatum)

def axisArg (i : ι) (x : κ → ℝ) := rowRead (readColumn B i) x

def heatPoint (i : ι) (p : ℝ × (κ → ℝ)) := (p.1,axisArg B i p.2)

def frameLog (i : ι) (p : ℝ × (κ → ℝ)) :=
  leverage B i * Function.uncurry (heatLog (√(leverage B i)) (u i)) (heatPoint B i p)

def frameD (i : ι) (p : ℝ × (κ → ℝ)) :=
  leverage B i * Function.uncurry (heatD (√(leverage B i)) (u i)) (heatPoint B i p)

def frameE (i : ι) (p : ℝ × (κ → ℝ)) :=
  leverage B i ^ 2 * (Function.uncurry (heatE (√(leverage B i)) (u i)) (heatPoint B i p) -
    (Function.uncurry (heatD (√(leverage B i)) (u i)) (heatPoint B i p))^2)

def frameT (i : ι) (p : ℝ × (κ → ℝ)) :=
  Real.cos p.1 * (frameE B u i p + frameD B u i p ^ 2) - axisArg B i p.2 * frameD B u i p

theorem axisArg_cont (i : ι) : Continuous (axisArg B i) := by
  unfold axisArg rowRead
  fun_prop

theorem axisArg_int (i : ι) : Integrable (axisArg B i) (gaussianRows κ) :=
  (rowRead_lp standardG_memLp (readColumn B i)).integrable (by norm_num)

theorem heatPoint_cont (i : ι) : Continuous (heatPoint B i) :=
  continuous_fst.prodMk ((axisArg_cont B i).comp continuous_snd)

theorem frameLog_cont (i : ι) : Continuous (frameLog B u i) :=
  continuous_const.mul ((heatLog_cont (√(leverage B i)) (u i)).comp (heatPoint_cont B i))

theorem frameD_cont (i : ι) : Continuous (frameD B u i) :=
  continuous_const.mul ((heatD_cont (√(leverage B i)) (u i)).comp (heatPoint_cont B i))

theorem frameE_cont (i : ι) : Continuous (frameE B u i) :=
  continuous_const.mul (((heatE_cont (√(leverage B i)) (u i)).comp (heatPoint_cont B i)).sub
    (((heatD_cont (√(leverage B i)) (u i)).comp (heatPoint_cont B i)).pow 2))

theorem frameT_cont (i : ι) : Continuous (frameT B u i) :=
  ((Real.continuous_cos.comp continuous_fst).mul ((frameE_cont B u i).add ((frameD_cont B u i).pow 2))).sub
    (((axisArg_cont B i).comp continuous_snd).mul (frameD_cont B u i))

theorem frameLog_bound (i : ι) : UniformBound (frameLog B u i) :=
  (UniformBound.const (leverage B i)).mul
    ((heatLog_bound (√(leverage B i)) (u i)).comp (heatPoint B i))

theorem frameD_bound (i : ι) : UniformBound (frameD B u i) :=
  (UniformBound.const (leverage B i)).mul
    ((heatD_bound (√(leverage B i)) (u i)).comp (heatPoint B i))

theorem frameE_bound (i : ι) : UniformBound (frameE B u i) :=
  (UniformBound.const (leverage B i ^ 2)).mul
    (((heatE_bound (√(leverage B i)) (u i)).comp (heatPoint B i)).sub
    (((heatD_bound (√(leverage B i)) (u i)).comp (heatPoint B i)).sq))

theorem frameT_control (i : ι) :
    ParamControl (gaussianRows κ) (fun t x => frameT B u i (t,x)) := by
  have h1 := (bound_cos.comp (Prod.fst : ℝ × (κ → ℝ) → ℝ)).mul
    ((frameE_bound B u i).add (frameD_bound B u i).sq)
  have h2 := (ParamControl.of_integrable (axisArg_int B i)).mul_right
    (G := fun t x => frameD B u i (t,x)) (frameD_bound B u i)
  exact (ParamControl.of_bound
    (F := fun t x => Real.cos t*(frameE B u i (t,x)+frameD B u i (t,x)^2)) h1).sub h2

variable [Fintype ι]

def frameProduct (p : ℝ × (κ → ℝ)) := Real.exp (∑ i, frameLog B u i p)

theorem frameProduct_cont : Continuous (frameProduct B u) :=
  Real.continuous_exp.comp (continuous_finsetSum Finset.univ (fun i _ => frameLog_cont B u i))

theorem frameProduct_bound : UniformBound (frameProduct B u) :=
  (UniformBound.sum (u := frameLog B u) (frameLog_bound B u)).exp

end
end V8.RealModel
