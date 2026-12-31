import V8Math.RealFrame
import V8Math.ComplexColumn

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] {X : Type*}

def pairToComplex (p : (κ → ℝ) × (κ → ℝ)) (j : κ) := complexStd (p.1 j,p.2 j)

theorem pairToComplex_preserving (κ : Type) [Fintype κ] :
    MeasurePreserving pairToComplex ((gaussianRows κ).prod (gaussianRows κ)) (complexRows κ) := by
  have h0 : MeasurePreserving complexStd (standardG.prod standardG) complexG :=
    ⟨complexStd_meas,rfl⟩
  have h1 := measurePreserving_pi (fun _ : κ => standardG.prod standardG)
    (fun _ => complexG) (f := fun _ => complexStd) (fun _ => h0)
  have h2 := (measurePreserving_arrowProdEquivProdArrow ℝ ℝ κ
    (fun _ => standardG) (fun _ => standardG)).symm
  exact h1.comp h2

theorem complexStd_cont : Continuous complexStd := by unfold complexStd;fun_prop

theorem complexStd_scale (a x y : ℝ) :
    complexStd (a*x,a*y) = (a:ℂ)*complexStd (x,y) := by
  simp only [complexStd,Complex.ofReal_mul]
  ring

theorem complexColumn_pairToComplex (B : κ → ι → ℝ) (x y : κ → ℝ) (i : ι) :
    complexColumn B (pairToComplex (x,y)) i =
      complexStd (axisArg B i x,axisArg B i y) := by
  simp only [complexColumn,pairToComplex,axisArg,readColumn,rowRead,complexStd,
    Complex.ofReal_sum,Complex.ofReal_mul,Finset.mul_sum,← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

theorem complexColumn_cont (B : κ → ι → ℝ) (i : ι) :
    Continuous (fun z => complexColumn B z i) := by unfold complexColumn;fun_prop

theorem UniformBound.rpow {f : X → ℝ} (hf : UniformBound f)
    (h0 : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 0 ≤ a) : UniformBound (fun x => f x ^ a) := by
  obtain ⟨M,hM,h⟩ := hf
  refine ⟨_, Real.rpow_nonneg hM a,fun x => ?_⟩
  rw [abs_of_nonneg (Real.rpow_nonneg (h0 x) _)]
  exact Real.rpow_le_rpow (h0 x) ((le_abs_self _).trans (h x)) ha

theorem UniformBound.prod [Fintype ι] {u : ι → X → ℝ}
    (h : ∀ i, UniformBound (u i)) : UniformBound (fun x => ∏ i, u i x) := by
  unfold UniformBound at h
  choose M hM h using h
  refine ⟨∏ i, M i,Finset.prod_nonneg (fun i _ => hM i),fun x => ?_⟩
  rw [Finset.abs_prod]
  exact Finset.prod_le_prod₀ (fun _ _ => abs_nonneg _) (fun i _ => h i x)

theorem preserved_integral [MeasurableSpace X] {Y : Type*} [MeasurableSpace Y]
    {μ : Measure X} {ν : Measure Y} {p : X → Y} (hp : MeasurePreserving p μ ν)
    {f : Y → ℝ} (mf : Measurable f) : (∫ y, f y ∂ν) = ∫ x, f (p x) ∂μ := by
  have h := integral_map hp.aemeasurable mf.aestronglyMeasurable
  rwa [hp.map_eq] at h

end
end V8.RealModel
