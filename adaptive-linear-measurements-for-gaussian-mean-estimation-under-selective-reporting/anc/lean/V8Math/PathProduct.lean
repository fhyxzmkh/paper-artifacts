import V8Math.PathEnvelope

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I]

def pathProduct (p : I → ℝ → ℝ → ℝ) (t : ℝ) (x : I → ℝ) := ∏ i, p i t (x i)
def pathSlope (p : I → ℝ → ℝ → ℝ) (d : I → ℝ → ℝ) (a : ℝ) (x : I → ℝ) :=
  ∑ i, (∏ j ∈ Finset.univ.erase i, p j a (x j))*d i (x i)

variable {a : ℝ} {p : I → ℝ → ℝ → ℝ} {d : I → ℝ → ℝ}

theorem path_product (h : ∀ i, PathField a (p i) (d i) volume) :
    PathField a (pathProduct p) (pathSlope p d a) volume := by
  refine ⟨fun t => Finset.measurable_prod _ fun i _ => ((h i).meas t).comp (measurable_pi_apply i),
    ?_,?_,?_⟩
  · exact Finset.measurable_sum _ fun i _ => (Finset.measurable_prod _ fun j _ =>
      ((h j).meas a).comp (measurable_pi_apply j)).mul ((h i).slope.comp (measurable_pi_apply i))
  · have ha : ∀ᵐ x : I → ℝ, ∀ i, HasDerivAt (fun t => p i t (x i)) (d i (x i)) a := by
      apply ae_all_iff.mpr
      exact fun i => (Measure.quasiMeasurePreserving_eval (fun _ : I => (volume : Measure ℝ)) i).ae
        (h i).deriv
    filter_upwards [ha] with x hx
    exact HasDerivAt.fun_finsetProd (u := Finset.univ) (f := fun i t => p i t (x i))
      (f' := fun i => d i (x i)) (fun i _ => hx i)
  choose M hM he using fun i => (h i).env
  refine ⟨fun x => 2^(Fintype.card I)*(∏ i, M i (x i)),?_,?_⟩
  · exact (Integrable.fintype_prod hM).const_mul _
  intro x
  simpa only [Finset.card_univ,pathProduct] using! near_prod Finset.univ (F := fun i t => p i t (x i)) (fun i => he i (x i))

structure BoundedPath {X : Type} [MeasurableSpace X] (a : ℝ)
    (f : ℝ → X → ℝ) (d : X → ℝ) : Prop where
  meas : ∀ t, Measurable (f t)
  slope : Measurable d
  deriv : ∀ x, HasDerivAt (fun t => f t x) (d x) a
  env : ∃ M : ℝ, ∀ x, NearBound a M (fun t => f t x)

variable {X : Type} [MeasurableSpace X] {μ : Measure X}
    {F G : ℝ → X → ℝ} {u v : X → ℝ}

theorem bounded_constant (a : ℝ) (mu : Measurable u) (hu : UniformBound u) :
    BoundedPath a (fun _ => u) (fun _ => 0) := by
  obtain ⟨M,_,h⟩ := hu
  exact ⟨fun _ => mu,measurable_const,fun x => hasDerivAt_const _ _,
    M,fun x => near_const a _ (h x)⟩

theorem BoundedPath.mul (hf : BoundedPath a F u) (hg : PathField a G v μ) :
    PathField a (fun t x => F t x*G t x) (fun x => u x*G a x+F a x*v x) μ := by
  refine ⟨fun t => (hf.meas t).mul (hg.meas t),
    (hf.slope.mul (hg.meas _)).add ((hf.meas _).mul hg.slope),?_,?_⟩
  · filter_upwards [hg.deriv] with x hx using (hf.deriv x).mul hx
  obtain ⟨b,hb⟩ := hf.env
  obtain ⟨M,hi,hM⟩ := hg.env
  exact ⟨_,hi.const_mul (2*b),fun x => (hb x).mul (hM x)⟩

end
end V8.RealModel
