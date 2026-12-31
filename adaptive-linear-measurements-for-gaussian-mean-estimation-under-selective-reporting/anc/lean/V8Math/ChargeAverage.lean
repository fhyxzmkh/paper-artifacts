import V8Math.MarkUpdate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {B q p M t a : ℝ} {f : ℝ → ℝ}

variable {c : ℝ}

def chargeDiff (B q c M t a : ℝ) (f : ℝ → ℝ) (u y : ℝ) :=
  markWeight f u * (nextCharge B q c (M+y) (t+a)-c)

def chargeAverage (B q c M t a : ℝ) (f : ℝ → ℝ) (u : ℝ) :=
  ∫ z, chargeDiff B q c M t a f u (gainDraw M t a u z) ∂standardG

theorem chargeDiff_abs (B M : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t+a) (hc : c ∈ Icc (0:ℝ) 1)
    (f : ℝ → ℝ) (u y : ℝ) :
    |chargeDiff B q c M t a f u y| ≤ markWeight f u := by
  have hn := nextCharge_range B c (M+y) hq ht
  rw [chargeDiff,abs_mul,abs_of_nonneg (markWeight_nonneg _ _)]
  exact mul_le_of_le_one_right (markWeight_nonneg _ _) (abs_le.mpr
    ⟨by linarith [hc.2,hn.1],by linarith [hc.1,hn.2]⟩)

theorem chargeAverage_meas (B q c M t a : ℝ) (mf : Measurable f) :
    Measurable (chargeAverage B q c M t a f) := by
  have hg : Measurable (fun p : ℝ × ℝ => M + gainDraw M t a p.1 p.2) := by
    unfold gainDraw gainDrift;fun_prop
  have hm : Measurable (fun p : ℝ × ℝ => chargeDiff B q c M t a f p.1 (gainDraw M t a p.1 p.2)) :=
    ((markWeight_meas mf).comp measurable_fst).mul
      ((nextCharge_meas B q measurable_const hg measurable_const).sub_const _)
  exact (hm.stronglyMeasurable.integral_prod_right' (ν := standardG)).measurable

theorem chargeAverage_abs (B M : ℝ) (hq : 0 ≤ q) (ht : 0 ≤ t+a) (hc : c ∈ Icc (0:ℝ) 1)
    (f : ℝ → ℝ) (u : ℝ) :
    ‖chargeAverage B q c M t a f u‖ ≤ markWeight f u := by
  have hi : Integrable (fun z => chargeDiff B q c M t a f u (gainDraw M t a u z)) standardG :=
    Integrable.of_bound (measurable_const.mul
      ((afterGain_meas _ _ _ _ _ _ _).sub_const c)).aestronglyMeasurable (markWeight f u)
        (ae_of_all _ fun z => chargeDiff_abs B M hq ht hc _ _ _)
  have he := integral_mono hi.norm (integrable_const (markWeight f u))
    (fun z => chargeDiff_abs B M hq ht hc _ _ _)
  rw [integral_const,probReal_univ,one_smul] at he
  exact (norm_integral_le_integral_norm _).trans he

theorem chargeAverage_le (h : Survives B p M t) (hc : c < 1) (hp : p ≤ q) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hv : 0 ≤ a-a^2/(1-t)) (hr : rawCharge B q M t ≤ c)
    (f : ℝ → ℝ) (u : ℝ) :
    chargeAverage B q c M t a f u ≤ 10241*(B^2/q*a)*pastCost B f u := by
  change (∫ z, markWeight f u * (afterGain B q c M t a u z-c) ∂standardG) ≤ _
  rw [integral_const_mul,integral_sub (afterGain_int _ _ _ _ hq (add_nonneg h.lower ha))
    (integrable_const _),integral_const,probReal_univ,one_smul,pastCost]
  have he := afterGain_inc h hc hp hq ha hv hr u
  linarith [mul_le_mul_of_nonneg_left he (markWeight_nonneg f u)]

theorem chargeAverage_step (h : Ready B p q c M t) (hp : p ≤ q) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (hv : 0 ≤ a-a^2/(1-t))
    (mf : Measurable f) (hf : MemLp f 2 standardG) (hr : InRange B f) :
    (∫ x, chargeAverage B q c M t a f (postSample M t x) ∂standardG) ≤
      153615*B^2*(Real.exp (p/4)/q)*priorEnergy f*a := by
  have hq' : 0 < q := by linarith
  have hJ := priorEnergy_nonneg f
  rcases h.1.2.eq_or_lt with he|hc
  · subst c
    simp only [chargeAverage,chargeDiff,nextCharge,ite_true,sub_self,mul_zero,integral_zero]
    positivity
  obtain ⟨hs,hh⟩ := h.2 hc
  obtain ⟨hi,he⟩ := hs.past_moment mf hf hr
  have hj := (hs.mark_moment mf hf hr).1
  have hi' : Integrable (fun x => chargeAverage B q c M t a f (postSample M t x)) standardG :=
    hj.mono' ((chargeAverage_meas _ _ _ _ _ _ mf).comp (postSample_meas _ _)).aestronglyMeasurable
      (ae_of_all _ fun x => chargeAverage_abs _ _ hq'.le (add_nonneg hs.lower ha) h.1 _ _)
  have k := integral_mono hi' (hi.const_mul (10241*(B^2/q*a)))
    (fun _ => chargeAverage_le hs hc hp hq ha hv hh _ _)
  rw [integral_const_mul] at k
  refine k.trans ((mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_)
  ring

end
end V8.RealModel
