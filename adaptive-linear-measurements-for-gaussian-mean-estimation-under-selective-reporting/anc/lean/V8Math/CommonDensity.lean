import V8Math.CommonMass
import V8Math.EqualChi

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X : Type} [MeasurableSpace X] {P Q G : Measure X}
    [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure G]
    {p q : X → ℝ} {c : ℝ}

theorem unit_variance (h : MemLp p 2 G) (hm : (∫ x, p x ∂G) = 1) :
    (∫ x, (p x-1)^2 ∂G) = (∫ x, p x^2 ∂G) - 1 := by
  simp_rw [show ∀ x, (p x-1)^2 = p x^2-2*p x+1 by intro x;ring]
  have hi := (h.integrable (by norm_num)).const_mul 2
  rw [integral_add (f := fun x => p x^2-2*p x) (h.integrable_sq.sub hi) (integrable_const _),
    integral_sub h.integrable_sq hi,integral_const_mul,hm,integral_const,probReal_univ,one_smul]
  ring

theorem unit_deviation (h : MemLp p 2 G) (hm : (∫ x, p x ∂G) = 1) :
    (∫ x, |p x-1| ∂G) ≤ √((∫ x, p x^2 ∂G) - 1) := by
  have hi : MemLp (fun x => p x-1) 2 G := h.sub (memLp_const _)
  have hh := integral_cauchy hi.abs (memLp_const (1:ℝ))
  simp only [mul_one,Pi.abs_apply,sq_abs,one_pow,integral_const,probReal_univ,
    one_smul,Real.sqrt_one,unit_variance h hm] at hh
  exact (le_abs_self _).trans hh

theorem common_density (hp : ProjectedDensity id P G p) (hq : ProjectedDensity id Q G q)
    (ip : MemLp p 2 G) (iq : MemLp q 2 G)
    (bp : √((∫ x, p x^2 ∂G)-1) ≤ c) (bq : √((∫ x, q x^2 ∂G)-1) ≤ c) :
    CommonMass P Q (1-c) := by
  let m (x : X) := min (p x) (q x)
  have hn (x : X) : 0 ≤ m x := le_min (hp.2.1 x) (hq.2.1 x)
  have hi := ip.integrable (by norm_num)
  have hj := iq.integrable (by norm_num)
  have hm : Integrable m G := hi.mono' (hp.1.min hq.1).aestronglyMeasurable (ae_of_all _ fun x => by
    rw [Real.norm_of_nonneg (hn _)]
    exact min_le_left _ _)
  refine ⟨G.withDensity (fun x => ENNReal.ofReal (m x)),?_,?_,?_⟩
  · have he := hp.2.2
    rw [Measure.map_id] at he
    rw [he]
    exact withDensity_mono (ae_of_all _ fun _ => ENNReal.ofReal_le_ofReal (min_le_left _ _))
  · have he := hq.2.2
    rw [Measure.map_id] at he
    rw [he]
    exact withDensity_mono (ae_of_all _ fun _ => ENNReal.ofReal_le_ofReal (min_le_right _ _))
  rw [Measure.real_def,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]
  have ha := hp.unit_mass measurable_id
  have hb := hq.unit_mass measurable_id
  have ik : Integrable (fun x => |p x-1|) G := (hi.sub (integrable_const _)).abs
  have il : Integrable (fun x => |q x-1|) G := (hj.sub (integrable_const _)).abs
  have hh : (∫ x, p x+q x ∂G) ≤ ∫ x, 2*m x + (|p x-1|+|q x-1|) ∂G := by
    apply integral_mono (hi.add hj) ((hm.const_mul _).add (ik.add il))
    intro x
    simp only [m,Pi.add_apply]
    rw [min_def]
    split <;> linarith [le_abs_self (p x-1),neg_le_abs (p x-1),
      le_abs_self (q x-1),neg_le_abs (q x-1)]
  rw [integral_add hi hj,ha,hb,integral_add (g := fun x => |p x-1|+|q x-1|)
    (hm.const_mul _) (ik.add il),integral_const_mul,integral_add ik il] at hh
  linarith [(unit_deviation ip ha).trans bp,(unit_deviation iq hb).trans bq]

end
end V8.RealModel
