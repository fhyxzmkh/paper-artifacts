import V8Math.SteinShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure RampField (I : Type) where
  level : I → ℝ
  bound : ∀ i, |level i| ≤ 0.012

namespace RampField
variable {I : Type} [Fintype I] (r : RampField I)

def coord (d : ℝ) (i : I) := millSignal (r.level i) d
def law (d : ℝ) := Measure.pi (r.coord d)
def shift (d : ℝ) (v x : I → ℝ) := ∏ i, rampShift (r.level i) d (v i) (x i)
def kernel (d : ℝ) (i : I) (x : I → ℝ) := millKappa (r.level i) d (x i)
def score (d : ℝ) (i : I) (x : I → ℝ) := rampScore (r.level i) d (x i)

instance probCoord (d : ℝ) (i : I) : IsProbabilityMeasure (r.coord d i) :=
  (mill_signed_band (r.bound i) d).1

instance probLaw (d : ℝ) : IsProbabilityMeasure (r.law d) := by unfold law;infer_instance

theorem eval (d : ℝ) (i : I) : MeasurePreserving (fun x => x i) (r.law d) (r.coord d i) :=
  by
    classical
    refine ⟨measurable_pi_apply i,?_⟩
    change (Measure.pi (r.coord d)).map (Function.eval i) = _
    rw [Measure.pi_map_eval]
    simp

theorem read_lp (d : ℝ) (i : I) : MemLp (fun x => x i) 2 (r.law d) :=
  (mill_signed_lp (r.bound i) d).comp_measurePreserving (r.eval d i)

omit [Fintype I] in
theorem kernel_meas (d : ℝ) (i : I) : Measurable (r.kernel d i) :=
  (millKappa_cont (r.bound i) d).measurable.comp (measurable_pi_apply i)

omit [Fintype I] in
theorem kernel_bound {d : ℝ} (hd : 0 < d) (i : I) : UniformBound (r.kernel d i) :=
  by
    obtain ⟨M,hM,hh⟩ := millKappa_uniform (r.bound i) hd
    exact ⟨M,hM,fun x => hh (x i)⟩

omit [Fintype I] in
theorem score_meas (d : ℝ) (i : I) : Measurable (r.score d i) :=
  (rampScore_meas _ _).comp (measurable_pi_apply i)

omit [Fintype I] in
theorem score_bound {d : ℝ} (hd : 0 < d) (i : I) : UniformBound (r.score d i) :=
  by
    obtain ⟨M,hM,hh⟩ := rampScore_bound (r.bound i) hd
    exact ⟨M,hM,fun x => hh (x i)⟩

theorem translated (d : ℝ) (v : I → ℝ) :
    ProjectedDensity (fun x => x+v) (r.law d) (r.law d) (r.shift d v) :=
  projected_independent (P := r.coord d) (f := fun i x => x+v i)
    (fun _ => measurable_id'.add_const _) (fun i => ramp_shift_density (r.bound i) d (v i))

theorem translate_test (d : ℝ) (v : I → ℝ) {g : (I → ℝ) → ℝ} (mg : Measurable g) :
    (∫ x, g (x+v) ∂r.law d) = ∫ x, g x*r.shift d v x ∂r.law d :=
  (r.translated d v).expect (measurable_id'.add_const _) mg

theorem shift_one (d : ℝ) (i : I) (a : ℝ) (x : I → ℝ) :
    r.shift d (a • unitRow i) x = rampShift (r.level i) d a (x i) := by
  classical
  rw [shift,Finset.prod_eq_single i]
  · simp [unitRow]
  · intro j _ hj
    simp [unitRow,Ne.symm hj,ramp_shift_zero (r.bound j)]
  · simp

end RampField

end
end V8.RealModel
