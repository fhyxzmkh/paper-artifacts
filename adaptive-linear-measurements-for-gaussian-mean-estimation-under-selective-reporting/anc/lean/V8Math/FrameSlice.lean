import V8Math.ComplexPairRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype ι] [Fintype κ] {B : κ → ι → ℝ} {f : ι → ℂ → ℝ}

def frameIntegrandC (B : κ → ι → ℝ) (f : ι → ℂ → ℝ) (z : κ → ℂ) :=
  ∏ i, f i (complexColumn B z i) ^ leverage B i

def frameMajorantC (B : κ → ι → ℝ) (f : ι → ℂ → ℝ) :=
  ∏ i, (∫ z, f i ((√(leverage B i):ℂ)*z) ∂complexG) ^ leverage B i

theorem frameIntegrandC_cont (B : κ → ι → ℝ) (hc : ∀ i, Continuous (f i)) :
    Continuous (frameIntegrandC B f) := by
  apply continuous_finsetProd
  intro i _
  exact ((hc i).comp (complexColumn_cont B i)).rpow_const (fun _ => Or.inr (leverage_nonneg B i))

theorem frameIntegrandC_nonneg (B : κ → ι → ℝ) (hf : ∀ i z, 0 ≤ f i z) (z : κ → ℂ) :
    0 ≤ frameIntegrandC B f z :=
  Finset.prod_nonneg fun i _ => Real.rpow_nonneg (hf i _) _

theorem frameIntegrandC_bound (B : κ → ι → ℝ) (hb : ∀ i, UniformBound (f i))
    (hf : ∀ i z, 0 ≤ f i z) : UniformBound (frameIntegrandC B f) :=
  UniformBound.prod (u := fun i z => f i (complexColumn B z i) ^ leverage B i)
    (fun i => ((hb i).comp (fun z => complexColumn B z i)).rpow (fun _ => hf _ _)
      (leverage_nonneg B i))

def complexSlice (a : ℝ) (g : ℂ → ℝ) (x : ℝ) :=
  ∫ y, g (complexStd (x,a*y)) ∂standardG

theorem complexSlice_cont (a : ℝ) {g : ℂ → ℝ} (hc : Continuous g) (hb : UniformBound g) :
    Continuous (complexSlice a g) := by
  obtain ⟨M,_,h⟩ := hb
  exact continuous_of_dominated (F := fun (x y : ℝ) => g (complexStd (x,a*y))) (μ := standardG)
    (fun x => (hc.comp (complexStd_cont.comp
      (continuous_const.prodMk (continuous_const.mul continuous_id)))).aestronglyMeasurable)
    (fun _ => ae_of_all _ fun _ => h _) (integrable_const M)
    (ae_of_all _ fun _ => hc.comp (complexStd_cont.comp (continuous_id.prodMk continuous_const)))

theorem complexSlice_bound (a : ℝ) {g : ℂ → ℝ} (hb : UniformBound g) :
    UniformBound (complexSlice a g) := by
  obtain ⟨M,hM,h⟩ := hb
  refine ⟨M,hM,fun x => ?_⟩
  rw [complexSlice,← Real.norm_eq_abs]
  exact (norm_integral_le_of_norm_le_const (ae_of_all _ fun _ => h _)).trans (by simp)

theorem complexSlice_mean (a : ℝ) {g : ℂ → ℝ} (hc : Continuous g) (hb : UniformBound g) :
    (∫ x, complexSlice a g (a*x) ∂standardG) = ∫ z, g ((a:ℂ)*z) ∂complexG := by
  have hm : Measurable (fun z : ℂ => g ((a:ℂ)*z)) :=
    (hc.comp (continuous_const.mul continuous_id)).measurable
  have hp : MeasurePreserving complexStd (standardG.prod standardG) complexG :=
    ⟨complexStd_meas,rfl⟩
  have hi := (hb.comp (fun z : ℂ => (a:ℂ)*z)).integrable (μ := complexG) hm
  rw [preserved_integral hp hm,integral_prod (fun p => g ((a:ℂ)*complexStd p))
    (hp.integrable_comp_of_integrable hi)]
  simp only [complexSlice,complexStd_scale]

end
end V8.RealModel
