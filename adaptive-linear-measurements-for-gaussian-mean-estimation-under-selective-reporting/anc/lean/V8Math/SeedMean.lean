import V8Math.ShiftRisk
import V8Math.NormalBayes

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X S : Type} [MeasurableSpace X] [MeasurableSpace S] {M : Measure S}
    [IsProbabilityMeasure M] {d : S → ℝ} {f : S × X → ℝ} {L : ℝ}

theorem integrate_seed_sq (md : Measurable d) (bd : UniformBound d) (θ : ℝ) :
    ((∫ x, d x ∂M)-θ)^2 ≤ ∫ x, (d x-θ)^2 ∂M := by
  obtain ⟨B,_,h⟩ := bd.sub (UniformBound.const θ)
  have hi : MemLp (fun x => d x-θ) 2 M := MemLp.of_bound
    (md.sub_const _).aestronglyMeasurable B (ae_of_all _ fun x => h x)
  have hh := integral_cauchy hi (memLp_const (1:ℝ))
  have hd : Integrable d M := bd.integrable md
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,sqrt_one,
    integral_sub hd (integrable_const _)] at hh
  have hk := pow_le_pow_left₀ (abs_nonneg _) hh 2
  rw [sq_abs,Real.sq_sqrt (integral_nonneg (fun _ => sq_nonneg _))] at hk
  exact hk

def seedMean (M : Measure S) (f : S × X → ℝ) (x : X) := ∫ s, f (s,x) ∂M

theorem seedMean_meas (mf : Measurable f) (M : Measure S) [IsProbabilityMeasure M] :
    Measurable (seedMean M f) := (mf.stronglyMeasurable.integral_prod_left' (μ := M)).measurable

theorem seedMean_bdd (mf : Measurable f) (hf : UniformBound f) (M : Measure S)
    [IsProbabilityMeasure M] : UniformBound (seedMean M f) := by
  obtain ⟨B,hB,h⟩ := hf
  refine ⟨B,hB,fun x => abs_integral_le_integral_abs.trans ?_⟩
  have hi : Integrable (fun s => f (s,x)) M :=
    Integrable.of_bound (mf.comp (measurable_id'.prodMk measurable_const)).aestronglyMeasurable
      B (ae_of_all _ fun s => h (s,x))
  exact (integral_mono hi.abs (integrable_const B) (fun s => h (s,x))).trans_eq (by simp)

theorem seedMean_loss (mf : Measurable f) (hf : UniformBound f) (θ : ℝ)
    (P : Measure X) [IsProbabilityMeasure P] :
    (∫ x, (seedMean M f x-θ)^2 ∂P) ≤ ∫ z, (f z-θ)^2 ∂M.prod P := by
  have hi := (hf.sub (UniformBound.const θ)).sq.integrable (μ := M.prod P)
    ((mf.sub_const _).pow_const 2)
  have hj := ((seedMean_bdd mf hf M).sub (UniformBound.const θ)).sq.integrable (μ := P)
    (((seedMean_meas mf M).sub_const _).pow_const _)
  rw [integral_prod_symm _ hi]
  apply integral_mono hj hi.integral_prod_right
  intro x
  have hm : Measurable (fun s => f (s,x)) := mf.comp (measurable_id'.prodMk measurable_const)
  exact integrate_seed_sq hm (hf.comp (fun s => (s,x))) θ

end
end V8.RealModel
