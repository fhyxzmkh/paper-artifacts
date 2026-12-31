import V8Math.GainGaussian

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P R : Measure Ω}
    {A B L W : Ω → ℝ} {ε c d : ℝ}

theorem gain_taylor (hl : ProjectedDensity id R P L) (ul : UniformBound L)
    (ma : Measurable A) (ha : Integrable A P) (hb : Integrable B P)
    (mw : Measurable W) (uw : UniformBound W) (he : 0 ≤ ε) (hn : 0 ≤ d)
    (hc : ∀ x, |W x| ≤ c) (hd : ∀ x, |L x-1-ε*W x| ≤ d) :
    |(∫ x, A x ∂R)-ε*(∫ x, B x*W x ∂P)| ≤
      |∫ x, A x ∂P|+ε*c*(∫ x, |A x-B x| ∂P)+d*((∫ x, |B x| ∂P)+(∫ x, |A x-B x| ∂P)) := by
  have hi : Integrable (fun x => A x*L x-ε*(B x*W x)) P :=
    (ul.mul_integrable hl.1 ha).sub ((uw.mul_integrable mw hb).const_mul _)
  have hj : Integrable (fun x => A x*L x-ε*(B x*W x)-A x) P := hi.sub ha
  have hk : Integrable (fun x => |A x-B x|) P := (ha.sub hb).abs
  have ht : Integrable (fun x => ε*c*|A x-B x|+d*|A x|) P :=
    (hk.const_mul _).add (ha.abs.const_mul _)
  have hp (x) : |A x*L x-ε*(B x*W x)-A x| ≤ ε*c*|A x-B x|+d*|A x| := by
    rw [show A x*L x-ε*(B x*W x)-A x =
        ε*W x*(A x-B x)+(L x-1-ε*W x)*A x by ring]
    refine (abs_add_le _ _).trans ?_
    simp only [abs_mul,abs_of_nonneg he]
    exact add_le_add (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hc x) he)
      (abs_nonneg _)) (mul_le_mul_of_nonneg_right (hd x) (abs_nonneg _))
  have h := abs_integral_le_integral_abs.trans (integral_mono hj.abs ht hp)
  have hm : Integrable (fun x => |B x|+|A x-B x|) P := hb.abs.add hk
  have hm' := integral_mono ha.abs hm (fun x => show |A x| ≤ |B x|+|A x-B x| by
    simpa [add_comm] using abs_sub_le (A x) (B x) 0)
  rw [integral_add hb.abs hk] at hm'
  rw [integral_sub hi ha,integral_sub (ul.mul_integrable hl.1 ha)
    ((uw.mul_integrable mw hb).const_mul _),integral_const_mul,
    integral_add (hk.const_mul _) (ha.abs.const_mul _),integral_const_mul,integral_const_mul] at h
  have he' : (∫ x, A x ∂R) = ∫ x, A x*L x ∂P := hl.expect measurable_id ma
  rw [he']
  have hee (a b : ℝ) : |a| ≤ |a-b|+|b| := by simpa using abs_sub_le a b 0
  linarith only [hee ((∫ x, A x*L x ∂P)-ε*(∫ x, B x*W x ∂P)) (∫ x, A x ∂P),
    h,mul_le_mul_of_nonneg_left hm' hn]

end
end V8.RealModel
