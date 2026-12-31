import V8Math.SteinCoordinate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem posterior_scalar_test {s : ℝ} (hs : s^2 = 1) (b g a : ℝ) :
    2*(g*((s-b)*a)) + 2*((s-b)*(b*g^2)) ≤ g^2+a^2 := by
  linarith only [sq_nonneg ((s-b)*g-a),sq_nonneg (b*g),congrArg (fun x => x*g^2) hs]

variable {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
  {P : Measure (Bool × X)} [IsProbabilityMeasure P] {T : Bool × X → Y}
  {b g : Y → ℝ} {a : Bool × X → ℝ}

theorem posterior_contraction (mt : Measurable T) (h : ConditionalView T P fairSign b)
    (hb : UniformBound b) (ma : Measurable a) (ha : UniformBound a)
    (hg : ConditionalView T P (fun x => (fairSign x-b (T x))*a x) g) (bg : UniformBound g) :
    (∫ x, g (T x)^2 ∂P) ≤ ∫ x, a x^2 ∂P := by
  let k := fun x => (fairSign x-b (T x))*a x
  let w := fun y => b y*g y^2
  have mk : Measurable k := (fairSign_meas.sub (h.1.comp mt)).mul ma
  have hk : UniformBound k := (fairSign_bound.sub (hb.comp T)).mul ha
  have mw : Measurable w := h.1.mul (hg.1.pow_const 2)
  have hw : UniformBound w := hb.mul bg.sq
  have gi : Integrable (fun x => g (T x)) P := (bg.comp T).integrable (hg.1.comp mt)
  have wi : Integrable (fun x => w (T x)) P := (hw.comp T).integrable (mw.comp mt)
  have hi : Integrable (fun x => g (T x)*k x) P := hk.mul_integrable mk gi
  have hj : Integrable (fun x => (fairSign x-b (T x))*w (T x)) P :=
    ((fairSign_bound.sub (hb.comp T)).mul (hw.comp T)).integrable
      ((fairSign_meas.sub (h.1.comp mt)).mul (mw.comp mt))
  have hh : Integrable (fun x => g (T x)^2) P := (bg.comp T).sq.integrable ((hg.1.comp mt).pow_const 2)
  have ha' : Integrable (fun x => a x^2) P := ha.sq.integrable (ma.pow_const _)
  have hx : (∫ x, g (T x)*k x ∂P) = ∫ x, g (T x)^2 ∂P := by
    simp_rw [sq]
    exact hg.test mt mk hk hg.1 gi
  have hy := h.centered mt fairSign_meas fairSign_bound hb mw wi
  have hc := integral_mono ((hi.const_mul 2).add (hj.const_mul 2)) (hh.add ha') (fun x =>
    posterior_scalar_test (show fairSign x^2 = 1 by unfold fairSign; split <;> norm_num)
      (b (T x)) (g (T x)) (a x))
  simp only [Pi.add_apply] at hc
  rw [integral_add (hi.const_mul 2) (hj.const_mul 2),integral_add hh ha',
    integral_const_mul,integral_const_mul,hx,hy] at hc
  linarith only [hc]

end
end V8.RealModel
