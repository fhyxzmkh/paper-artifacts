import V8Math.RangeSlice

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {v : NNReal} {f g : ℝ → ℝ} {l : ℕ}

open scoped Topology

theorem partial_le (v : NNReal) (f : ℝ → ℝ) (N : ℕ) (x : ℝ) :
    |partialShift v f N x| ≤ |f x| := by
  rw [slice_sum]
  split <;> simp

theorem partial_limit (v : NNReal) (f : ℝ → ℝ) (x : ℝ) :
    Tendsto (fun N => partialShift v f N x) atTop (𝓝 (f x)) := by
  apply tendsto_const_nhds.congr'
  filter_upwards [eventually_gt_atTop (sliceIndex v x)] with N h
  rw [slice_sum,ite_eq_left h]

theorem partial_mean (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG) :
    Tendsto (fun N => ∫ x, partialShift v f N x ∂standardG) atTop (𝓝 (∫ x, f x ∂standardG)) :=
  tendsto_integral_of_dominated_convergence (fun x => |f x|)
    (fun N => ((slice_family hv mf hf N).part_meas _).aestronglyMeasurable)
    (hf.integrable (by norm_num)).abs (fun N => ae_of_all _ (partial_le v f N))
    (ae_of_all _ (partial_limit v f))

theorem partial_energy_le (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (N : ℕ) : priorEnergy (partialShift v f N) ≤ priorEnergy f :=
  integral_mono ((slice_family hv mf hf N).part_lp _).integrable_sq hf.integrable_sq
    (fun x => sq_le_sq.mpr (partial_le v f N x))

theorem centered_partial_bound (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (N : ℕ) (x : ℝ) : centerAtG (partialShift v f N) x ^ 2 ≤ 2*markWeight f x := by
  have h := slice_family hv mf hf N
  have he := h.marked_square Finset.univ x
  simp only [markWeight,Finset.sum_add_distrib,← h.part_square,← h.part_energy] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (sq_le_sq.mpr (partial_le _ _ _ _)) (partial_energy_le hv mf hf N)) (by norm_num))

theorem centered_partial_limit (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hz : (∫ x, f x ∂standardG) = 0) (x : ℝ) :
    Tendsto (fun N => centerAtG (partialShift v f N) x) atTop (𝓝 (f x)) := by
  have he := (partial_limit v f x).sub (partial_mean hv mf hf)
  rw [hz,sub_zero] at he
  exact he

theorem centered_partial_l2 (hv : 1/2 ≤ (v:ℝ)) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hz : (∫ x, f x ∂standardG) = 0) :
    Tendsto (fun N => ∫ x, (centerAtG (partialShift v f N) x-f x)^2 ∂standardG)
      atTop (𝓝 0) := by
  let g := fun N x => (centerAtG (partialShift v f N) x-f x)^2
  have mg (N : ℕ) : Measurable (g N) :=
    ((((slice_family hv mf hf N).part_meas _).sub_const _).sub mf).pow_const _
  have hi : Integrable (fun x => 6*markWeight f x) standardG :=
    (hf.integrable_sq.add (integrable_const _)).const_mul _
  have hb (N : ℕ) (x : ℝ) : ‖g N x‖ ≤ 6*markWeight f x := by
    rw [Real.norm_of_nonneg (show 0 ≤ g N x from sq_nonneg _)]
    unfold g
    have hj := centered_partial_bound hv mf hf N x
    unfold markWeight at hj ⊢
    nlinarith [priorEnergy_nonneg f,sq_nonneg (centerAtG (partialShift v f N) x+f x)]
  have hl (x : ℝ) : Tendsto (fun N => g N x) atTop (𝓝 (0:ℝ)) := by
    have hh := ((centered_partial_limit hv mf hf hz x).sub_const (f x)).pow 2
    simpa only [sub_self,zero_pow (by decide : 2 ≠ 0)] using hh
  simpa only [integral_zero] using tendsto_integral_of_dominated_convergence
    (f := fun _ => (0:ℝ)) _ (fun N => (mg N).aestronglyMeasurable) hi
    (fun N => ae_of_all _ (hb N)) (ae_of_all _ hl)

end
end V8.RealModel
