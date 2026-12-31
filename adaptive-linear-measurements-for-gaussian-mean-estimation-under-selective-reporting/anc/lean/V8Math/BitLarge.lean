import V8Math.BitGeometric

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace PrivateBit

theorem Growth.large {L B δ e x A z : ℝ} {q : Encoder}
    (g : Growth q.meanBit δ e) (hL : 0 < L) (hB : 0 < B) (hd : δ ∈ Ioc (0:ℝ) 1)
    (hδ : 1/L ≤ δ) (hu : δ ≤ L) (hb : δ*B = Real.log 3) (hx : x = -1+3/L)
    (hg : δ ≤ 1-δ-x) (he : 0 ≤ e) (ha : 2*e ≤ A)
    (hm : Q z ≤ Real.exp (2*B-6*Real.log 3)*(A-2*e))
    (hk : 4*e*L^2 ≤ Real.exp (2*B-6*Real.log 3)*(A-2*e))
    (hz : H z ≤ B-1/L) : q.meanBit x ≤ A := by
  by_contra! hh
  have hp : -1 ≤ x := by rw [hx];exact le_add_of_nonneg_right (by positivity)
  have ht := g.iterate hd.1 hg hp (show 1-δ ≤ 1 by linarith [hd.1])
  have hn := last_steps hB hd.1 hδ hb hx hg
  have hr := Real.exp_le_exp.mpr hn
  rw [Real.exp_natCast_mul,Real.exp_log (by norm_num)] at hr
  have h₀ : Real.exp (2*B-6*Real.log 3)*(A-2*e) ≤ q.meanBit (1-δ) :=
    (mul_le_mul hr (sub_le_sub hh.le le_rfl) (sub_nonneg.mpr ha)
      (by positivity)).trans (ht.trans (sub_le_self _ (by positivity)))
  have hc := strict_growth_cap (f := q) (x := 1-δ) (y := 1) hL (by linarith [hd.1])
    (by rw [sub_sub_cancel,hb]) hz (hm.trans h₀) (by rwa [sub_sub_cancel])
      (by rwa [sub_sub_cancel])
  have hi := g (1-δ) ⟨by linarith [hd.2],by linarith [hd.1]⟩ 1
    ⟨by norm_num,le_rfl⟩ ⟨by linarith,by linarith [hd.1]⟩
  have hl := (le_div_iff₀ (pow_pos hL 2)).mpr (hk.trans h₀)
  rw [sub_mul,one_div,inv_mul_eq_div] at hc
  linarith only [hc,hl,hi]

theorem excess_bound {L B δ b t x A z : ℝ} {f : Encoder} (hr : f.Rising δ)
    (hs : ∀ v ∈ Icc (-1:ℝ) 1, f.meanBit v < b/4)
    (hL : 0 < L) (hB : 0 < B) (hd : δ ∈ Ioc (0:ℝ) 1) (hδ : 1/L ≤ δ)
    (hu : δ ≤ L) (hb : δ*B = Real.log 3) (hx : x = -1+3/L) (hg : δ ≤ 1-δ-x)
    (hw : b ∈ Ioc (0:ℝ) 1) (ht : 0 ≤ t) (hkt : Real.exp (δ*(t+δ/2)) ≤ 1.5)
    (ha : 2*(b*Q t) ≤ A)
    (hm : Q z ≤ Real.exp (2*B-6*Real.log 3)*(A-2*(b*Q t)))
    (hk : 4*(b*Q t)*L^2 ≤ Real.exp (2*B-6*Real.log 3)*(A-2*(b*Q t)))
    (hz : H z ≤ B-1/L) : (f.excess b).meanBit x ≤ A := by
  have h : Growth (f.excess b).meanBit δ (b*Q t) :=
    fun _ hv _ hy hxy => (Encoder.growth hw hv hy hs hr hd.1 hxy ht hkt)
  exact h.large hL hB hd hδ hu hb hx hg (mul_nonneg hw.1.le (Q_pos _).le) ha hm hk hz

end PrivateBit

end
end V8.RealModel
