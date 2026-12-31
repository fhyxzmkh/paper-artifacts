import V8Math.PositiveDensity
import V8Math.RowTranslate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

def normalSample (N : ℕ) (μ : ℝ) := copies (gaussianReal μ 1) N

instance normalSample_prob (N : ℕ) (μ : ℝ) : IsProbabilityMeasure (normalSample N μ) := by
  unfold normalSample
  infer_instance

theorem normalSample_translate (N : ℕ) (μ a : ℝ) :
    MeasurePreserving (fun x : Fin N → ℝ => fun i => x i+a) (normalSample N μ)
      (normalSample N (μ+a)) :=
  measurePreserving_pi (fun _ => gaussianReal μ 1) (fun _ => gaussianReal (μ+a) 1)
    (f := fun _ y => y+a) (fun _ => ⟨measurable_id'.add_const _,gaussianReal_map_add_const _⟩)

theorem normalSample_density (N : ℕ) (a : ℝ) :
    normalSample N a = byDensity (gaussianRows (Fin N)) (rowWeight (fun _ => a)) := by
  have h := (normalSample_translate N 0 a).map_eq
  rw [zero_add] at h
  exact h.symm.trans (rowTranslate_law (fun _ => a)).2.2

theorem normalSample_KL (N : ℕ) (a : ℝ) :
    klDiv (normalSample N 0) (normalSample N a) = ENNReal.ofReal (N*a^2/2) := by
  let w := fun _ : Fin N => a
  have hi : Integrable (rowRead w) (gaussianRows (Fin N)) :=
    (rowRead_lp standardG_memLp w).integrable (by norm_num)
  have hf : PositiveDensity (gaussianRows (Fin N)) (rowWeight w) := by
    refine ⟨rowWeight_meas _,fun _ => exp_pos _,(rowWeight_lp _).integrable (by norm_num),
      ?_,rowWeight_one _⟩
    simp only [rowWeight,log_exp]
    exact hi.sub (integrable_const _)
  have hh := hf.reverse
  have he := hh.2
  simp only [rowWeight,log_exp] at he
  rw [integral_sub hi (integrable_const _),rowRead_zero_mean,integral_const,
    probReal_univ,one_smul] at he
  rw [normalSample_density N a]
  refine (ENNReal.ofReal_toReal hh.1).symm.trans ?_
  apply congrArg ENNReal.ofReal
  simpa only [w,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
    zero_sub,neg_neg] using he

theorem normalSample_KL_shift (N : ℕ) (a b : ℝ) :
    klDiv (normalSample N a) (normalSample N b) = ENNReal.ofReal (N*(b-a)^2/2) := by
  rw [← normalSample_KL]
  apply le_antisymm
  · have h := klDiv_map_le (normalSample N 0) (normalSample N (b-a))
      (normalSample_translate N 0 a).measurable
    rwa [(normalSample_translate N 0 a).map_eq,(normalSample_translate N (b-a) a).map_eq,
      zero_add,sub_add_cancel] at h
  · have h := klDiv_map_le (normalSample N a) (normalSample N b)
      (normalSample_translate N a (-a)).measurable
    rwa [(normalSample_translate N a (-a)).map_eq,(normalSample_translate N b (-a)).map_eq,
      add_neg_cancel,← sub_eq_add_neg] at h

end
end V8.RealModel
