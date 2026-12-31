import V8Math.BoundedView

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem uniform_tagged {X : Type} {f : Bool × X → ℝ}
    (h : ∀ b, UniformBound (fun x => f (b,x))) : UniformBound f := by
  obtain ⟨M,m,hm⟩ := h true
  obtain ⟨N,n,hn⟩ := h false
  refine ⟨max M N,le_max_of_le_left m,?_⟩
  rintro ⟨_|_,x⟩
  · exact le_max_of_le_right (hn x)
  exact le_max_of_le_left (hm x)

theorem fairSign_bound {X : Type} : UniformBound (fairSign (X := X)) :=
  ⟨1,zero_le_one,fun x => by unfold fairSign;split <;> norm_num⟩

structure RampDuo (I : Type) where
  branch : Bool → RampField I

namespace RampDuo
variable {I J : Type} [Fintype I] [Fintype J] (r : RampDuo I) {d : ℝ}

def law (d : ℝ) := fairLaw ((r.branch true).law d) ((r.branch false).law d)
def score (d : ℝ) (i : I) (x : Bool × (I → ℝ)) := (r.branch x.1).score d i x.2
def kernel (d : ℝ) (i : I) (x : Bool × (I → ℝ)) := (r.branch x.1).kernel d i x.2
def relative (d : ℝ) (v : I → ℝ) (a : ℝ) (x : Bool × (I → ℝ)) :=
  (r.branch x.1).relative d v a x.2
def rate (d : ℝ) (v : I → ℝ) (x : Bool × (I → ℝ)) := (r.branch x.1).rate d v x.2

instance prob (d : ℝ) : IsProbabilityMeasure (r.law d) := by unfold law;infer_instance

omit [Fintype I] in
theorem score_meas (d : ℝ) (i : I) : Measurable (r.score d i) :=
  measurable_from_prod_countable_right fun b => (r.branch b).score_meas d i

omit [Fintype I] in
theorem kernel_meas (d : ℝ) (i : I) : Measurable (r.kernel d i) :=
  measurable_from_prod_countable_right fun b => (r.branch b).kernel_meas d i

omit [Fintype I] in
theorem score_bound (hd : 0 < d) (i : I) : UniformBound (r.score d i) :=
  uniform_tagged fun b => (r.branch b).score_bound hd i

omit [Fintype I] in
theorem kernel_bound (hd : 0 < d) (i : I) : UniformBound (r.kernel d i) :=
  uniform_tagged fun b => (r.branch b).kernel_bound hd i

theorem relative_meas (d : ℝ) (v : I → ℝ) (a : ℝ) : Measurable (r.relative d v a) :=
  measurable_from_prod_countable_right fun b => (r.branch b).relative_meas d v a

theorem relative_bound (hd : 0 < d) (v : I → ℝ) (a : ℝ) : UniformBound (r.relative d v a) :=
  uniform_tagged fun b => (r.branch b).relative_bound hd v a

theorem rate_meas (d : ℝ) (v : I → ℝ) : Measurable (r.rate d v) :=
  measurable_from_prod_countable_right fun b => (r.branch b).rate_meas d v

theorem rate_bound (hd : 0 < d) (v : I → ℝ) : UniformBound (r.rate d v) :=
  uniform_tagged fun b => (r.branch b).rate_bound hd v

theorem read_lp (d : ℝ) (i : I) : MemLp (fun x => x.2 i) 2 (r.law d) :=
  (fairLaw_lp ((measurable_pi_apply i).comp (measurable_snd (α := Bool)))).mpr
    ⟨(r.branch true).read_lp _ _,(r.branch false).read_lp _ _⟩

end RampDuo

end
end V8.RealModel
