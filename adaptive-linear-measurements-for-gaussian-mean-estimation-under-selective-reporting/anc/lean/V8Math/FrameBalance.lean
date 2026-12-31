import V8Math.FrameDeriv

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] (B : κ → ι → ℝ) (u : ι → HeatDatum)

variable [Fintype ι]

def frameFlux (i : ι) (p : ℝ × (κ → ℝ)) := frameProduct B u p * frameD B u i p
def frameSlope (i : ι) (p : ℝ × (κ → ℝ)) :=
  Real.cos p.1*frameProduct B u p*(frameE B u i p+frameD B u i p*frameGram B u i p)
def frameBalance (i : ι) (p : ℝ × (κ → ℝ)) :=
  frameSlope B u i p - axisArg B i p.2*frameFlux B u i p

theorem frameFlux_bound (i : ι) : UniformBound (frameFlux B u i) :=
  (frameProduct_bound B u).mul (frameD_bound B u i)

theorem frameFlux_cont (i : ι) : Continuous (frameFlux B u i) :=
  (frameProduct_cont B u).mul (frameD_cont B u i)

theorem frameGram_bound (i : ι) : UniformBound (frameGram B u i) :=
  UniformBound.sum (u := fun j p => frameD B u j p*gramEntry B i j)
    (fun j => (frameD_bound B u j).mul (UniformBound.const _))

theorem frameGram_cont (i : ι) : Continuous (frameGram B u i) :=
  continuous_finsetSum Finset.univ (fun j _ => (frameD_cont B u j).mul continuous_const)

theorem frameSlope_bound (i : ι) : UniformBound (frameSlope B u i) :=
  ((bound_cos.comp (Prod.fst : ℝ × (κ → ℝ) → ℝ)).mul (frameProduct_bound B u)).mul
    ((frameE_bound B u i).add ((frameD_bound B u i).mul (frameGram_bound B u i)))

theorem frameSlope_cont (i : ι) : Continuous (frameSlope B u i) :=
  ((Real.continuous_cos.comp continuous_fst).mul (frameProduct_cont B u)).mul
    ((frameE_cont B u i).add ((frameD_cont B u i).mul (frameGram_cont B u i)))

theorem frameFlux_direction (i : ι) (x : κ → ℝ) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => frameFlux B u i (t,x+r • readColumn B i))
      (frameSlope B u i (t,x+s • readColumn B i)) s := by
  have h := (frameProduct_direction B u i x s t).mul (frameD_direction B u i x s t)
  convert h using 1
  · rfl
  dsimp only [frameSlope]
  ring

theorem frameBalance_integral (i : ι) (t : ℝ) :
    Integrable (fun x => frameBalance B u i (t,x)) (gaussianRows κ) ∧
    (∫ x, frameBalance B u i (t,x) ∂gaussianRows κ) = 0 := by
  let F := fun x => frameFlux B u i (t,x)
  let G := fun x => frameSlope B u i (t,x)
  have bf : UniformBound F := (frameFlux_bound B u i).comp (fun x : κ → ℝ => (t,x))
  have bg : UniformBound G := (frameSlope_bound B u i).comp (fun x : κ → ℝ => (t,x))
  have mf : Measurable F :=
    ((frameFlux_cont B u i).comp (continuous_const.prodMk continuous_id)).measurable
  have mg : Measurable G :=
    ((frameSlope_cont B u i).comp (continuous_const.prodMk continuous_id)).measurable
  have hi := bf.mul_integrable mf (axisArg_int B i)
  have hg : Integrable G (gaussianRows κ) := bg.integrable mg
  have he := gaussianRows_stein (readColumn B i) (bf.integrable mf) hg hi
    (fun x s => frameFlux_direction B u i x s t)
  refine ⟨hg.sub hi,?_⟩
  unfold frameBalance
  rw [integral_sub hg hi]
  exact sub_eq_zero.mpr he.symm

end
end V8.RealModel
