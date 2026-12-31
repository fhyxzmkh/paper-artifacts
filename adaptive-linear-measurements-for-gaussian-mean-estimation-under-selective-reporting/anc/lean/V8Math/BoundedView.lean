import V8Math.SteinChange

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {X Y : Type} [mX : MeasurableSpace X] [mY : MeasurableSpace Y]
    {P : Measure X} [IsProbabilityMeasure P] {T : X → Y} {f : X → ℝ} {b g : Y → ℝ}

theorem conditionalView_bounded (mt : Measurable T) (mf : Measurable f) (hf : UniformBound f)
    (P : Measure X) [IsProbabilityMeasure P] :
    ∃ b, ConditionalView T P f b ∧ UniformBound b := by
  have hi := hf.integrable mf (μ := P)
  obtain ⟨M,hM,h⟩ := hf
  have hl := condExp_mono (m := mY.comap T) (integrable_const (-M)) hi
    (ae_of_all _ fun x => (abs_le.mp (h x)).1)
  have hu := condExp_mono (m := mY.comap T) hi (integrable_const M)
    (ae_of_all _ fun x => (abs_le.mp (h x)).2)
  rw [condExp_const mt.comap_le] at hl hu
  obtain ⟨a,ma,ha⟩ := conditionalView_exists T P f
  let b := fun y => max (-M) (min M (a y))
  have hm : Measurable b := by unfold b;fun_prop
  refine ⟨b,⟨hm,?_⟩,M,hM,fun y => abs_le.mpr ⟨le_max_left _ _,max_le
    (by linarith) (min_le_left _ _)⟩⟩
  filter_upwards [ha,hl,hu] with x hx h₁ h₂
  change max (-M) (min M ((a ∘ T) x)) = _
  rw [hx,min_eq_right h₂,max_eq_right h₁]

theorem ConditionalView.test (h : ConditionalView T P f b) (mt : Measurable T)
    (mf : Measurable f) (hf : UniformBound f) (mg : Measurable g)
    (hi : Integrable (fun x => g (T x)) P) :
    (∫ x, g (T x)*f x ∂P) = ∫ x, g (T x)*b (T x) ∂P := by
  have hm : Measurable[mY.comap T] T := Measurable.of_comap_le le_rfl
  have he := condExp_mul_of_stronglyMeasurable_left (mg.comp hm).stronglyMeasurable
    (hf.mul_integrable mf hi) (hf.integrable mf)
  have hj := integral_condExp (μ := P) (f := (fun x => g (T x))*f) mt.comap_le
  refine hj.symm.trans (integral_congr_ae ?_)
  filter_upwards [he,h.2] with x hx hx'
  exact hx.trans (congrArg (fun v => g (T x)*v) hx'.symm)

theorem ConditionalView.centered (h : ConditionalView T P f b) (mt : Measurable T)
    (mf : Measurable f) (hf : UniformBound f) (hb : UniformBound b) (mg : Measurable g)
    (hi : Integrable (fun x => g (T x)) P) :
    (∫ x, (f x-b (T x))*g (T x) ∂P) = 0 := by
  have hj : Integrable (fun x => g (T x)*b (T x)) P :=
    (hb.comp T).mul_integrable (h.1.comp mt) hi
  simp_rw [mul_comm (_ - _),mul_sub]
  rw [integral_sub (hf.mul_integrable mf hi) hj,h.test mt mf hf mg hi,sub_self]

end
end V8.RealModel
