import V8Math.DecayField

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f g : ℝ → ℝ} {a : ℝ} {F : ℝ → ℝ → ℝ}

theorem path_extend (m : ∀ t, Measurable (F t)) (mg : Measurable g)
    (hg : ∀ᵐ x, HasDerivAt (fun t => F t x) (g x) a)
    (hi : Integrable (F a)) {L : ℝ → ℝ} (hL : Integrable L)
    (hl : ∀ x, ∀ t ∈ pathNear a, ∀ u ∈ pathNear a,
      |F t x-F u x| ≤ L x * |t-u|) : PathField a F g volume := by
  refine ⟨m,mg,hg,fun x => |F a x|+|L x|,hi.abs.add hL.abs,?_⟩
  intro x
  constructor
  · intro t ht
    have hd : |t-a| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [ht.1,ht.2]
    have hm := (hl x t ht a (mem_of_mem_nhds (path_mem a))).trans
      (mul_le_mul (le_abs_self (L x)) hd (abs_nonneg _) (abs_nonneg _))
    linarith [abs_sub_abs_le_abs_sub (F t x) (F a x)]
  · intro t ht u hu
    apply (hl x t ht u hu).trans
    exact mul_le_mul_of_nonneg_right ((le_abs_self _).trans
      (le_add_of_nonneg_left (abs_nonneg _))) (abs_nonneg _)

theorem DecayDerivative.translate (h : DecayDerivative f g) (hi : Integrable f) (d : ℝ) :
    PathField 0 (pathShift f d) (fun x => d*g x) volume := by
  obtain ⟨K,hK⟩ := h.decay
  refine path_extend (fun t => h.cont.measurable.comp (measurable_id.add_const _))
    (h.meas.const_mul _) ?_ ?_
    (falling_exp_int.const_mul (K*exp |d| * |d|)) ?_
  · filter_upwards [h.full] with x hx
    have he : HasDerivAt f (g x) (x+0*d) := by simpa
    have hd := he.comp 0 (((hasDerivAt_id' (0:ℝ)).mul_const d).const_add x)
    simpa only [Function.comp_def,one_mul,mul_comm (g x)] using! hd
  · unfold pathShift
    simpa only [zero_mul,add_zero] using hi
  intro x t ht u hu
  have hh (y : ℝ) (hy : y ∈ pathNear 0) : |x+y*d-x| ≤ |d| := by
    rw [add_sub_cancel_left,abs_mul]
    apply mul_le_of_le_one_left (abs_nonneg _)
    rw [abs_le]
    constructor <;> linarith [hy.1,hy.2]
  apply (h.lip hK (hh t ht) (hh u hu)).trans
  rw [show x+t*d-(x+u*d)=(t-u)*d by ring,abs_mul]
  exact le_of_eq (by ring)

end
end V8.RealModel
