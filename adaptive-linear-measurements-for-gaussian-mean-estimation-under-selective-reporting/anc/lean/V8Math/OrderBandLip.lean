import V8Math.OrderBand
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section
namespace Ranks

/-- Turning a lower bound on the mass of an interval into a logarithmic
bound on the distance between the two corresponding quantiles. -/
private theorem distance_of_tail_gap {ε t a b u v : ℝ}
    (he : ε ∈ Icc (0 : ℝ) (1/2)) (ht : 0 < t) (ha : t/2 ≤ a)
    (hab : a ≤ b) (hu : 0 < u) (huQ : u ≤ (1+ε)*Q b)
    (hgap : (1-ε)*(Q a-Q b) ≤ v-u) :
    b-a ≤ (6/t)*(log v-log u) := by
  have hminus : 0 < 1-ε := by linarith [he.2]
  have hplus : 0 < 1+ε := by linarith [he.1]
  let r := (1-ε)/(1+ε)
  have hr : 0 ≤ r := (div_pos hminus hplus).le
  have hr₁ : 0 ≤ 1-r := sub_nonneg.mpr ((div_le_one hplus).mpr (by linarith [he.1]))
  have hr₃ : 1/3 ≤ r := (le_div_iff₀ hplus).mpr (by linarith [he.2])
  have hQa := Q_pos a
  have hQb := Q_pos b
  have hstep : 0 ≤ (1-ε)*(Q a-Q b) :=
    mul_nonneg hminus.le (sub_nonneg.mpr (Q_anti.antitone hab))
  have hv : 0 < v := by linarith only [hu,hgap,hstep]
  have hmix : 0 < r*(Q a/Q b)+(1-r)*1 := by
    exact add_pos_of_pos_of_nonneg (mul_pos (div_pos hminus hplus) (div_pos hQa hQb))
      (mul_nonneg hr₁ zero_le_one)
  have hratio : r*(Q a/Q b)+(1-r)*1 ≤ v/u := by
    calc
      _ = 1+((1-ε)*(Q a-Q b))/((1+ε)*Q b) := by
        dsimp [r]
        field_simp
        ring
      _ ≤ 1+((1-ε)*(Q a-Q b))/u := by
        gcongr
      _ ≤ 1+(v-u)/u := by
        gcongr
      _ = v/u := by
        field_simp
        ring
  have hj := strictConcaveOn_log_Ioi.concaveOn.2
    (show Q a/Q b ∈ Ioi (0:ℝ) from div_pos hQa hQb)
    (show (1:ℝ) ∈ Ioi 0 by norm_num) hr hr₁ (show r+(1-r)=1 by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero] at hj
  have hlog : r * log (Q a/Q b) ≤ log v-log u := by
    rw [← Real.log_div hv.ne' hu.ne']
    exact hj.trans (Real.log_le_log hmix hratio)
  have hlevel : t*(b-a)/2 ≤ log (Q a/Q b) := by
    rw [Real.log_div hQa.ne' hQb.ne']
    have h := level_increase t hab
    unfold level at h
    nlinarith only [h,mul_nonneg (show 0 ≤ a+b-t by linarith only [ha,hab])
      (sub_nonneg.mpr hab)]
  have hscale : t*(b-a)/6 ≤ r*(t*(b-a)/2) := by
    have h := mul_nonneg (sub_nonneg.mpr hr₃) (mul_nonneg ht.le (sub_nonneg.mpr hab))
    nlinarith only [h]
  have h := hscale.trans ((mul_le_mul_of_nonneg_left hlevel hr).trans hlog)
  rw [div_mul_eq_mul_div,le_div_iff₀ ht]
  linarith only [h]

/-- Log-tail mass controls spatial distance under the two-sided density band. -/
theorem tail_gap_log_distance {ε t a b u v : ℝ}
    (he : ε ∈ Icc (0 : ℝ) (1/2)) (ht : 0 < t) (ha : t/2 ≤ a)
    (hab : a ≤ b) (hu : 0 < u) (huQ : u ≤ (1+ε)*Q b)
    (hgap : (1-ε)*(Q a-Q b) ≤ v-u) :
    b-a ≤ (6/t)*(log v-log u) :=
  distance_of_tail_gap he ht ha hab hu huQ hgap

private theorem cutoff_tail {n : ℕ} {ε t : ℝ} (z : Zone n ε t) :
    2*cutoff t ε n / (1-ε) ≤ Q (t/2) := by
  have ht := z.tp
  have he : 0 < 1-ε := by linarith [z.sel.2]
  have h1 : 1 ≤ t^2 := by nlinarith [z.big]
  have hden : 0 < t^2+1 := by positivity
  have hrough : phi t*t ≤ Q t*(t^2+1) :=
    (div_le_iff₀ hden).mp (by simpa only [mul_div_assoc] using mills_lower t)
  have hm : phi t/t ≤ 2*Q t := by
    rw [div_le_iff₀ ht]
    have hq := mul_le_mul_of_nonneg_left (show t^2+1 ≤ 2*t^2 by linarith) (Q_pos t).le
    have h := hrough.trans hq
    apply (mul_le_mul_iff_of_pos_right ht).mp
    nlinarith only [h]
  have hratio : 16*Q t ≤ Q (t/2) := by
    apply (Real.log_le_log_iff (mul_pos (by norm_num) (Q_pos t)) (Q_pos _)).mp
    rw [Real.log_mul (by norm_num) (Q_pos t).ne',
      show (16:ℝ) = 2^4 by norm_num,Real.log_pow]
    have h := level_increase t (show t/2 ≤ t by linarith)
    unfold level at h
    nlinarith [Real.log_two_lt_d9,z.big]
  apply le_trans _ hratio
  rw [div_le_iff₀ he]
  have h := z.tau_high.trans (show 2*phi t/t ≤ 4*Q t by rw [mul_div_assoc]; linarith only [hm])
  have hq := mul_nonneg (Q_pos t).le (show 0 ≤ 1/2-ε by linarith [z.sel.2])
  nlinarith only [h,hq]

private theorem logLip_of_tail {n : ℕ} {ε t : ℝ} (z : Zone n ε t)
    {f T : ℝ → ℝ} (mf : Measurable f) (hT : StrictAnti T)
    (hprob : ∀ x, 0 < x → T (f x) = min x (2*cutoff t ε n))
    (hband : ∀ a, T a ∈ Icc ((1-ε)*Q a) ((1+ε)*Q a))
    (hgap : ∀ {a b}, a ≤ b → (1-ε)*(Q a-Q b) ≤ T a-T b) :
    LogLip f (6/t) := by
  have hτ := z.tau_pos
  have hε : ε ∈ Icc (0:ℝ) (1/2) := ⟨z.sel.1.le,z.sel.2⟩
  have hminus : 0 < 1-ε := by linarith [z.sel.2]
  have hanti : ∀ {x y}, 0 < x → x ≤ y → f y ≤ f x := by
    intro x y hx hxy
    apply hT.le_iff_ge.mp
    rw [hprob x hx,hprob y (hx.trans_le hxy)]
    exact min_le_min_right _ hxy
  refine ⟨by positivity [z.tp],mf,hanti,?_⟩
  intro x y hx hxy
  have hy := hx.trans_le hxy
  let u := min x (2*cutoff t ε n)
  let v := min y (2*cutoff t ε n)
  have hu : 0 < u := lt_min hx (by positivity)
  have hfy : t/2 ≤ f y := by
    apply Q_anti.le_iff_ge.mp
    have h := (hband (f y)).1
    rw [hprob y hy] at h
    calc
      Q (f y) ≤ v/(1-ε) := (le_div_iff₀ hminus).mpr (by linarith only [h])
      _ ≤ 2*cutoff t ε n/(1-ε) := div_le_div_of_nonneg_right (min_le_right _ _) hminus.le
      _ ≤ Q (t/2) := cutoff_tail z
  have haber := hanti hx hxy
  have hfirst := (hband (f x)).2
  rw [hprob x hx] at hfirst
  have hsecond := hgap haber
  rw [hprob y hy,hprob x hx] at hsecond
  have hdistance := distance_of_tail_gap hε z.tp hfy haber hu hfirst hsecond
  have hlog := (log_lip hτ).diff hx hxy
  unfold clippedLog at hlog
  have hlog' : log v-log u ≤ log y-log x := by
    dsimp [u,v]
    linarith only [hlog]
  exact hdistance.trans (mul_le_mul_of_nonneg_left hlog' (by positivity [z.tp]))

private theorem right_interval {P : Measure ℝ} [IsProbabilityMeasure P] {a b : ℝ}
    (hab : a ≤ b) : P.real (Ioc a b) = P.real (Ioi a)-P.real (Ioi b) := by
  rw [← Ioi_sdiff_Ioi,measureReal_sdiff (Ioi_subset_Ioi hab) measurableSet_Ioi]

private theorem left_interval {P : Measure ℝ} [IsProbabilityMeasure P] {a b : ℝ}
    (hab : a ≤ b) : P.real (Ioc (-b) (-a)) = P.real (Iic (-a))-P.real (Iic (-b)) := by
  have h : Iic (-a) \ Iic (-b) = Ioc (-b) (-a) := by
    ext x
    simp [and_comm]
  rw [← h,measureReal_sdiff (Iic_subset_Iic.mpr (neg_le_neg hab)) measurableSet_Iic]

theorem Zone.rightQuantile_logLip {n : ℕ} {ε t : ℝ} (z : Zone n ε t)
    {P : Measure ℝ} (hp : InBand 0 ε P) :
    LogLip (rightQuantile P (cutoff t ε n)) (6/t) := by
  let _ := hp.1
  have hf := hp.full (by linarith [z.sel.2])
  have hm := inverse_meas hf
  refine logLip_of_tail z (T := fun a => P.real (Ioi a))
    (by unfold rightQuantile clippedProbability; fun_prop) ?_ ?_ ?_ ?_
  · intro a b hab
    change P.real (Ioi b) < P.real (Ioi a)
    rw [hf.tail,hf.tail]
    exact sub_lt_sub_left (hf.strict hab) _
  · intro x hx
    rw [hf.tail,rightQuantile,inverse_eq hf (complement_inside (z.probability_mem hx)),
      sub_sub_cancel]
    rfl
  · intro a
    simpa only [real_tail,sub_zero] using band_event z.sel.2 hp (measurableSet_Ioi (a := a))
  · intro a b hab
    have h := (band_event z.sel.2 hp (measurableSet_Ioc (a := a) (b := b))).1
    rwa [right_interval hab,right_interval hab,real_tail,real_tail,sub_zero,sub_zero] at h

theorem Zone.leftQuantile_logLip {n : ℕ} {ε t : ℝ} (z : Zone n ε t)
    {P : Measure ℝ} (hp : InBand 0 ε P) :
    LogLip (leftQuantile P (cutoff t ε n)) (6/t) := by
  let _ := hp.1
  have hf := hp.full (by linarith [z.sel.2])
  have hm := inverse_meas hf
  refine logLip_of_tail z (T := fun a => P.real (Iic (-a)))
    (by unfold leftQuantile clippedProbability; fun_prop) ?_ ?_ ?_ ?_
  · intro a b hab
    change P.real (Iic (-b)) < P.real (Iic (-a))
    rw [← cdf_eq_real,← cdf_eq_real]
    exact hf.strict (neg_lt_neg hab)
  · intro x hx
    rw [leftQuantile,neg_neg,← cdf_eq_real,inverse_eq hf (z.probability_mem hx)]
    rfl
  · intro a
    simpa only [gaussian_left_tail,sub_zero,neg_neg] using
      band_event z.sel.2 hp (measurableSet_Iic (a := -a))
  · intro a b hab
    have h := (band_event z.sel.2 hp (measurableSet_Ioc (a := -b) (b := -a))).1
    rwa [left_interval hab,left_interval hab,gaussian_left_tail,gaussian_left_tail,
      sub_zero,neg_neg,sub_zero,neg_neg] at h

theorem Zone.gaussianEnvelope_logLip {n : ℕ} {ε t w : ℝ} (z : Zone n ε t)
    (hw : w ∈ Icc (1-ε) (1+ε))
    (hin : ∀ x, 0 < x → clippedProbability (cutoff t ε n) x/w ∈ Ioo (0:ℝ) 1) :
    LogLip (gaussianEnvelope w (cutoff t ε n)) (6/t) := by
  have hpos : 0 < w := lt_of_lt_of_le (by linarith [z.sel.2]) hw.1
  have hm := inverse_meas (gaussian_full 0 zero_lt_one)
  refine logLip_of_tail z (T := fun a => w*Q a)
    (by unfold gaussianEnvelope clippedProbability; fun_prop)
    (fun _ _ hab => mul_lt_mul_of_pos_left (Q_anti hab) hpos) ?_ ?_ ?_
  · intro x hx
    rw [gaussianEnvelope_tail (hin x hx),mul_div_cancel₀ _ hpos.ne']
    rfl
  · intro a
    exact ⟨mul_le_mul_of_nonneg_right hw.1 (Q_pos a).le,
      mul_le_mul_of_nonneg_right hw.2 (Q_pos a).le⟩
  · intro a b hab
    rw [← mul_sub]
    exact mul_le_mul_of_nonneg_right hw.1 (sub_nonneg.mpr (Q_anti.antitone hab))

theorem Zone.upperEnvelope_logLip {n : ℕ} {ε t : ℝ} (z : Zone n ε t) :
    LogLip (gaussianEnvelope (1+ε) (cutoff t ε n)) (6/t) :=
  z.gaussianEnvelope_logLip ⟨by linarith [z.sel.1],le_rfl⟩ (fun _ hx => z.upperProbability_mem hx)

theorem Zone.lowerEnvelope_logLip {n : ℕ} {ε t : ℝ} (z : Zone n ε t) :
    LogLip (gaussianEnvelope (1-ε) (cutoff t ε n)) (6/t) :=
  z.gaussianEnvelope_logLip ⟨le_rfl,by linarith [z.sel.1]⟩ (fun _ hx => z.lowerProbability_mem hx)

end Ranks
end
end V8.RealModel

