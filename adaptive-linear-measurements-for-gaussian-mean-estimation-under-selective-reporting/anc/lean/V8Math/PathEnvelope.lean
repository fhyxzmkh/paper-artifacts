import V8Math.ProxyInformation
import Mathlib.Analysis.Calculus.ParametricIntegral

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology Classical

def pathNear (a : ℝ) := Ioo (a-1/2) (a+1/2)
theorem path_mem (a : ℝ) : pathNear a ∈ 𝓝 a :=
  Ioo_mem_nhds (by linarith) (by linarith)

def NearBound (a M : ℝ) (f : ℝ → ℝ) :=
  (∀ t ∈ pathNear a, |f t| ≤ M) ∧
  ∀ t ∈ pathNear a, ∀ u ∈ pathNear a, |f t-f u| ≤ M*|t-u|

variable {a b c : ℝ} {f g : ℝ → ℝ}

theorem NearBound.nonneg (h : NearBound a b f) : 0 ≤ b :=
  (abs_nonneg _).trans (h.1 a (mem_of_mem_nhds (path_mem a)))

theorem NearBound.relax (h : NearBound a b f) (he : b ≤ c) : NearBound a c f :=
  ⟨fun t ht => (h.1 t ht).trans he,fun t ht u hu =>
    (h.2 t ht u hu).trans (mul_le_mul_of_nonneg_right he (abs_nonneg _))⟩

theorem near_const (a x : ℝ) (h : |x| ≤ b) : NearBound a b (fun _ => x) :=
  ⟨fun _ _ => h,fun _ _ _ _ => by rw [sub_self,abs_zero];exact mul_nonneg ((abs_nonneg _).trans h) (abs_nonneg _)⟩

theorem NearBound.mul (hf : NearBound a b f) (hg : NearBound a c g) :
    NearBound a (2*b*c) (fun t => f t*g t) := by
  have hb := hf.nonneg
  have hc := hg.nonneg
  constructor
  · intro t ht
    rw [abs_mul]
    exact (mul_le_mul (hf.1 _ ht) (hg.1 _ ht) (abs_nonneg _) hb).trans
      (by nlinarith)
  intro t ht u hu
  rw [show f t*g t-f u*g u = (f t-f u)*g t+f u*(g t-g u) by ring]
  apply (abs_add_le _ _).trans
  rw [abs_mul,abs_mul]
  apply (add_le_add (mul_le_mul (hf.2 t ht u hu) (hg.1 _ ht) (abs_nonneg _) (by positivity))
    (mul_le_mul (hf.1 _ hu) (hg.2 t ht u hu) (abs_nonneg _) hb)).trans
  exact le_of_eq (by ring)

theorem near_prod {I : Type} (s : Finset I) {F : I → ℝ → ℝ} {M : I → ℝ}
    (h : ∀ i, NearBound a (M i) (F i)) :
    NearBound a (2^s.card*(∏ i ∈ s, M i)) (fun t => ∏ i ∈ s, F i t) := by
  induction s using Finset.induction_on with
  | empty =>
    simp only [Finset.card_empty,pow_zero,Finset.prod_empty,mul_one]
    exact near_const _ _ (by norm_num)
  | @insert i s hi ih =>
    simp only [Finset.card_insert_of_notMem hi,Finset.prod_insert hi]
    exact ((h i).mul ih).relax (le_of_eq (by rw [pow_succ];ring))

structure PathField {X : Type} [MeasurableSpace X] (a : ℝ)
    (F : ℝ → X → ℝ) (d : X → ℝ) (μ : Measure X) : Prop where
  meas : ∀ t, Measurable (F t)
  slope : Measurable d
  deriv : ∀ᵐ x ∂μ, HasDerivAt (fun t => F t x) (d x) a
  env : ∃ M : X → ℝ, Integrable M μ ∧ ∀ x, NearBound a (M x) (fun t => F t x)

theorem PathField.integral {X : Type} [MeasurableSpace X] {F : ℝ → X → ℝ} {d : X → ℝ}
    {μ : Measure X} (h : PathField a F d μ) :
    Integrable d μ ∧ HasDerivAt (fun t => ∫ x, F t x ∂μ) (∫ x, d x ∂μ) a := by
  obtain ⟨M,hi,hm⟩ := h.env
  have hl : Integrable (F a) μ := hi.mono' (h.meas _).aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs];exact (hm x).1 _ (mem_of_mem_nhds (path_mem a)))
  refine hasDerivAt_integral_of_dominated_loc_of_lip (F := F) (path_mem a)
    (Eventually.of_forall fun t => (h.meas t).aestronglyMeasurable) hl
    h.slope.aestronglyMeasurable (ae_of_all _ fun x => ?_) hi h.deriv
  apply LipschitzOnWith.of_dist_le_mul
  intro t ht u hu
  rw [Real.dist_eq,Real.dist_eq,Real.coe_nnabs,abs_of_nonneg (hm x).nonneg]
  exact (hm x).2 t ht u hu

end
end V8.RealModel
