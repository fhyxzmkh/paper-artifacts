import V8Math.OrderWidthMean

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

variable {ε t K L : ℝ} {p q : ℝ → ℝ} (z : Zone n ε t)

theorem mean_difference {k : ℕ} {τ : ℝ} (h : Cut n k τ)
    (hp : LogLip p K) (hq : LogLip q L) :
    Integrable (average k (fun x => (p x-q x)/2)) (uniformSample n) ∧
    rankMean n k (fun x => (p x-q x)/2) = (rankMean n k p-rankMean n k q)/2 := by
  have hi := (hp.average_lp h).integrable (by norm_num)
  have hj := (hq.average_lp h).integrable (by norm_num)
  have e : average (n := n) k (fun x => (p x-q x)/2) =
      fun y => (average k p y-average k q y)/2 := by
    funext y
    simp_rw [div_eq_inv_mul]
    rw [average_smul,average_sub]
  unfold rankMean
  rw [e]
  refine ⟨(hi.sub hj).div_const _,?_⟩
  rw [integral_div,integral_sub hi hj]

include z

theorem Zone.width_average (he : Endpoints p q ε (cutoff t ε n))
    (hp : LogLip p K) (hq : LogLip q L) :
    |(rankMean n (ranks t ε) p-rankMean n (ranks t ε) q)/2-centralWidth (radius ε) t| ≤
      1610*radius ε/t^5 := by
  let τ := cutoff t ε n
  let A := radius ε
  let k := ranks t ε
  let f := fun x => (p x-q x)/2-scaledWidth A t τ x
  have ha : 0 < A := z.ap
  have ht := z.tp
  have mm : Measurable f := by
    have hm := hp.meas
    have hn := hq.meas
    have hh := (log_lip z.tau_pos).meas
    unfold f scaledWidth τ
    fun_prop
  have hh := average_expect z.cut (f := f) (c := 1004*A/t^5) (d := 300*A/t^5)
    (by positivity) (fun x hx => (z.width_error he hx).trans_eq (by unfold A;ring)) mm
  have hd := mean_difference z.cut hp hq
  have hg := scaled_integral z.cut A t
  have hu : |(rankMean n k p-rankMean n k q)/2-rankMean n k (scaledWidth A t τ)| ≤
      1004*A/t^5 + 2*(300*A/t^5) := by
    have r := hh.2
    unfold f at r
    simp_rw [average_sub _ (fun x => (p x-q x)/2) (scaledWidth A t τ)] at r
    rw [integral_sub hd.1 hg.1] at r
    rw [← hd.2]
    exact r
  apply (abs_sub_le _ (rankMean n k (scaledWidth A t τ)) _).trans
  apply (add_le_add hu z.scaled_bias).trans_eq
  unfold A
  ring

end Ranks

end
end V8.RealModel
