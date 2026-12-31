import V8Math.OrderBand

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

namespace Ranks

variable {n k : ℕ} {τ : ℝ}

theorem inverse_monotoneOn {P : Measure ℝ} (hp : FullCDF P) :
    MonotoneOn (inverse P) (Ioo (0:ℝ) 1) := by
  intro a ha b hb hab
  exact (inverse_le hp ha _).mpr ((inverse_eq hp hb).symm ▸ hab)

theorem order_monotone_map {s : Set ℝ} {f : ℝ → ℝ} {y : Reports n}
    (hf : MonotoneOn f s) (hy : ∀ i, y i ∈ s) (i : Fin n) :
    order i (f ∘ y) = f (order i y) := by
  have hm : Monotone ((f ∘ y) ∘ Tuple.sort y) :=
    fun i j hij => hf (hy (Tuple.sort y i)) (hy (Tuple.sort y j)) (order_mono y hij)
  have he := (Tuple.comp_sort_eq_comp_iff_monotone (f := f ∘ y) (σ := Tuple.sort y)).mpr hm
  exact (congrFun he i).symm

theorem average_monotone_map {s : Set ℝ} {f : ℝ → ℝ} {y : Reports n}
    (hf : MonotoneOn f s) (hy : ∀ i, y i ∈ s) :
    average k id (f ∘ y) = average k f y := by
  simp only [average,total,id_eq,order_monotone_map hf hy]

theorem average_agrees_below {a : ℝ} {y : Reports n} (h : k ≤ below y a) {f g : ℝ → ℝ}
    (he : ∀ x < a, f x = g x) : average k f y = average k g y := by
  unfold average total
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  by_cases hi : i.val < k
  · rw [he _ ((order_lt i y a).mpr (hi.trans_le h))]
  · simp [entry,hi]

def coupledDraw (P : Measure ℝ) (u : Reports n) : Reports n :=
  inverse P ∘ mirror u

theorem coupledDraw_law {P : Measure ℝ} (hp : FullCDF P) :
    MeasurePreserving (coupledDraw (n := n) P) (uniformSample n) (repetitions (Fin n) P) := by
  let _ := hp.prob
  exact measurePreserving_pi (fun _ => uniformCoin) (fun _ => P)
    (f := fun _ => inverse P ∘ complement) (fun _ => (inverse_law hp).comp complement_law)

def rawTailMidpoint (k : ℕ) (y : Reports n) :=
  (average k id y-average k id (fun i => -y i))/2

theorem rawTailMidpoint_meas (n k : ℕ) : Measurable (rawTailMidpoint (n := n) k) :=
  ((average_meas n k measurable_id).sub ((average_meas n k measurable_id).comp
    (Measurable.of_eval (fun i => (measurable_pi_apply i).neg)))).div_const _

def coupledTailMidpoint (P : Measure ℝ) (k : ℕ) (τ : ℝ) (u : Reports n) :=
  (average k (rightQuantile P τ) u-average k (leftQuantile P τ) (mirror u))/2

def uncappedEvent (n k : ℕ) (τ : ℝ) : Set (Reports n) :=
  event n (Ici k) (2*τ) ∩ mirror ⁻¹' event n (Ici k) (2*τ)

theorem uncappedEvent_meas (n k : ℕ) (τ : ℝ) : MeasurableSet (uncappedEvent n k τ) :=
  (event_meas _ _ _).inter ((mirror_law n).measurable (event_meas _ _ _))

theorem uncappedEvent_compl_mass (n k : ℕ) (τ : ℝ) :
    (uniformSample n).real (uncappedEvent n k τ)ᶜ ≤ 2*chance n (Iio k) (2*τ) := by
  have he : (uncappedEvent n k τ)ᶜ =
      event n (Iio k) (2*τ) ∪ mirror ⁻¹' event n (Iio k) (2*τ) := by
    ext u
    simp [uncappedEvent,event,not_le]
  let s := event n (Iio k) (2*τ)
  have hm : (uniformSample n).real (mirror ⁻¹' s) = (uniformSample n).real s := by
    rw [Measure.real_def,← Measure.map_apply (mirror_law n).measurable (event_meas _ _ _),
      (mirror_law n).map_eq,← Measure.real_def]
  rw [he]
  change (uniformSample n).real (s ∪ mirror ⁻¹' s) ≤ 2*(uniformSample n).real s
  exact (measureReal_union_le _ _).trans (by rw [hm,two_mul])

theorem coupledTailMidpoint_eq {P : Measure ℝ} (hp : FullCDF P) {u : Reports n}
    (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) (he : u ∈ uncappedEvent n k τ) :
    rawTailMidpoint k (coupledDraw P u) = coupledTailMidpoint P k τ u := by
  have hm : ∀ i, mirror u i ∈ Ioo (0:ℝ) 1 := fun i => complement_inside (hu i)
  have ha : MonotoneOn (fun x => -inverse P (1-x)) (Ioo (0:ℝ) 1) := by
    intro x hx y hy hxy
    exact neg_le_neg (inverse_monotoneOn hp (complement_inside hy) (complement_inside hx) (by linarith))
  have hright := average_agrees_below he.1
    (f := rightQuantile P τ) (g := fun x => inverse P (1-x)) (fun x hx => by
      simp [rightQuantile,clippedProbability,min_eq_left hx.le])
  have hleft := average_agrees_below he.2
    (f := leftQuantile P τ) (g := fun x => -inverse P x) (fun x hx => by
      simp [leftQuantile,clippedProbability,min_eq_left hx.le])
  have hn (y : Reports n) (f : ℝ → ℝ) :
      average k (fun x => -f x) y = -average k f y := by
    simpa only [neg_one_mul] using average_smul k (-1) f y
  rw [rawTailMidpoint,coupledTailMidpoint,hright,hleft,hn,
    show (fun i => -coupledDraw P u i) = (fun x => -inverse P (1-x)) ∘ u from rfl,
    average_monotone_map ha hu,hn,
    show coupledDraw P u = inverse P ∘ mirror u from rfl,
    average_monotone_map (inverse_monotoneOn hp) hm]
  ring

theorem rawTailMidpoint_translate (h : Cut n k τ) (y : Reports n) (μ : ℝ) :
    rawTailMidpoint k (fun i => y i+μ) = rawTailMidpoint k y+μ := by
  have ha : MonotoneOn (fun x : ℝ => x+μ) univ := fun _ _ _ _ hab => add_le_add hab le_rfl
  have hb : MonotoneOn (fun x : ℝ => x+(-μ)) univ := fun _ _ _ _ hab => add_le_add hab le_rfl
  have hc : (fun i => -(y i+μ)) = (fun x => x+(-μ)) ∘ (fun i => -y i) := by
    funext i
    change -(y i+μ) = -y i + -μ
    ring
  simp only [rawTailMidpoint,hc]
  rw [show (fun i => y i+μ) = (fun x => x+μ) ∘ y from rfl,
    average_monotone_map ha (fun _ => mem_univ _),
    average_monotone_map hb (fun _ => mem_univ _)]
  simp only [average_add,h.constant]
  change (average k id y+μ-(average k id (fun i => -y i)+(-μ)))/2 =
    (average k id y-average k id (fun i => -y i))/2+μ
  ring

theorem centeredLaw_map_add (P : Measure ℝ) (μ : ℝ) :
    (centeredLaw P μ).map (fun x => x+μ) = P := by
  rw [centeredLaw,Measure.map_map (by fun_prop) (by fun_prop)]
  have he : (fun x : ℝ => x+μ) ∘ (fun x => x-μ) = id := by
    funext x
    simp
  rw [he,Measure.map_id]

def coupledReports (P : Measure ℝ) (μ : ℝ) (u : Reports n) : Reports n :=
  fun i => coupledDraw (centeredLaw P μ) u i+μ

theorem coupledReports_law {P : Measure ℝ} {μ ε : ℝ} (hp : InBand μ ε P) (he : ε < 1) :
    MeasurePreserving (coupledReports (n := n) P μ) (uniformSample n) (repetitions (Fin n) P) := by
  let _ := hp.1
  let _ := (centeredLaw_band hp).1
  have hs : MeasurePreserving (fun y : Reports n => fun i => y i+μ)
      (repetitions (Fin n) (centeredLaw P μ)) (repetitions (Fin n) P) :=
    measurePreserving_pi (fun _ => centeredLaw P μ) (fun _ => P)
      (f := fun _ x => x+μ) (fun _ => ⟨by fun_prop,centeredLaw_map_add P μ⟩)
  exact hs.comp (coupledDraw_law ((centeredLaw_band hp).full he))

theorem clippedTailMidpoint_sq {P : Measure ℝ} {μ ε : ℝ} (hp : InBand μ ε P) (he : ε < 1)
    (hμ : μ ∈ Icc (-1:ℝ) 1) (hcut : Cut n k τ) {u : Reports n}
    (hu : ∀ i, u i ∈ Ioo (0:ℝ) 1) :
    (clipLocation (rawTailMidpoint k (coupledReports P μ u))-μ)^2 ≤
      coupledTailMidpoint (centeredLaw P μ) k τ u ^ 2 +
        (uncappedEvent n k τ)ᶜ.indicator (fun _ => (4:ℝ)) u := by
  by_cases hb : u ∈ uncappedEvent n k τ
  · rw [indicator_of_notMem (show u ∉ (uncappedEvent n k τ)ᶜ by exact not_not_intro hb),add_zero]
    apply (clipLocation_sq hμ _).trans_eq
    change (rawTailMidpoint k (fun i => coupledDraw (centeredLaw P μ) u i+μ)-μ)^2 = _
    rw [rawTailMidpoint_translate hcut,
      coupledTailMidpoint_eq ((centeredLaw_band hp).full he) hu hb,add_sub_cancel_right]
  · rw [indicator_of_mem (show u ∈ (uncappedEvent n k τ)ᶜ from hb)]
    have hx := clipLocation_mem (rawTailMidpoint k (coupledReports P μ u))
    have hbound : |clipLocation (rawTailMidpoint k (coupledReports P μ u))-μ| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hx.1,hx.2,hμ.1,hμ.2]
    have hs := sq_le_sq.mpr (show |clipLocation (rawTailMidpoint k (coupledReports P μ u))-μ| ≤ |(2:ℝ)| by
      simpa only [abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] using hbound)
    linarith [sq_nonneg (coupledTailMidpoint (centeredLaw P μ) k τ u)]

theorem Cut.lower_count_tail (h : Cut n k τ) (hτ : 2*τ ≤ 1) :
    chance n (Iio k) (2*τ) ≤ exp (-(k:ℝ)/4) := by
  let Y : Fin n → Reports n → ℝ := fun i y => -y i
  have mY (i : Fin n) : Measurable (Y i) := (measurable_pi_apply i).neg
  have hY : iIndepFun Y (uniformSample n) :=
    iIndepFun_pi (μ := fun _ : Fin n => uniformCoin)
      (X := fun _ x => -x) (fun _ => measurable_neg.aemeasurable)
  have hc : hits Y (-(2*τ)) = fun y => below y (2*τ) := by
    funext y
    simp [hits,Y,below]
  have hprob (i : Fin n) : prob (uniformSample n) Y (-(2*τ)) i = 2*τ := by
    have hset : {y | -(2*τ) < Y i y} = (fun y => y i) ⁻¹' Iio (2*τ) := by
      ext y
      simp [Y]
    rw [prob,hset,Measure.real_def,← Measure.map_apply (coordinate i).measurable measurableSet_Iio,
      (coordinate i).map_eq,← Measure.real_def]
    exact coin_prob ⟨by linarith [h.tp],hτ⟩
  have hr : rate (uniformSample n) Y (-(2*τ)) = n*(2*τ) := by simp [rate,hprob]
  have hm := pgf mY hY (-(2*τ)) (1/2) (by norm_num)
  rw [hc,hr,show n*(2*τ)*((1:ℝ)/2-1) = -(k:ℝ) by rw [h.size]; ring] at hm
  have hi := test_integrable (uniformSample n) mY (-(2*τ)) (fun j => ((1:ℝ)/2)^j)
  rw [hc] at hi
  have he : ((1:ℝ)/2)^k * chance n (Iio k) (2*τ) ≤ exp (-(k:ℝ)) := by
    apply le_trans _ hm
    rw [← chance_integral]
    classical
    apply integral_mono ((integrable_const _).indicator (event_meas n (Iio k) (2*τ))) hi
    intro y
    by_cases hy : y ∈ event n (Iio k) (2*τ)
    · rw [indicator_of_mem hy]
      exact pow_le_pow_of_le_one (by norm_num) (by norm_num) (Nat.le_of_lt hy)
    · rw [indicator_of_notMem hy]
      positivity
  have hhalf : (1:ℝ)/2 = exp (-log 2) := by
    rw [exp_neg,exp_log (by norm_num : (0:ℝ)<2),one_div]
  calc
    _ ≤ exp (-(k:ℝ))/((1:ℝ)/2)^k := (le_div_iff₀ (by positivity)).mpr (by simpa only [mul_comm] using he)
    _ = exp ((k:ℝ)*(log 2-1)) := by
      rw [hhalf,← exp_natCast_mul,← exp_sub]
      congr 1
      ring
    _ ≤ _ := by
      apply exp_le_exp.mpr
      apply le_trans (mul_le_mul_of_nonneg_left (by linarith [log_two_lt_d9] : log 2-1 ≤ -1/4)
        (Nat.cast_nonneg k))
      ring_nf
      rfl

theorem Zone.uncappedEvent_compl_tail {ε t : ℝ} (z : Zone n ε t) :
    (uniformSample n).real (uncappedEvent n (ranks t ε) (cutoff t ε n))ᶜ ≤
      2*exp (-(ranks t ε:ℝ)/4) :=
  (uncappedEvent_compl_mass _ _ _).trans
    (mul_le_mul_of_nonneg_left (z.cut.lower_count_tail (by linarith [z.tau_small])) (by norm_num))

theorem Zone.clippedTailMidpoint_risk {ε t K L μ : ℝ} {P : Measure ℝ} (z : Zone n ε t)
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1)
    (hr : LogLip (rightQuantile (centeredLaw P μ) (cutoff t ε n)) K)
    (hl : LogLip (leftQuantile (centeredLaw P μ) (cutoff t ε n)) L) :
    (∫ y, (clipLocation (rawTailMidpoint (ranks t ε) y)-μ)^2 ∂repetitions (Fin n) P) ≤
      (∫ u, coupledTailMidpoint (centeredLaw P μ) (ranks t ε) (cutoff t ε n) u^2 ∂uniformSample n) +
      8*exp (-(ranks t ε:ℝ)/4) := by
  have he : ε < 1 := by linarith [z.sel.2]
  have hm : Measurable (fun y : Reports n => (clipLocation (rawTailMidpoint (ranks t ε) y)-μ)^2) :=
    ((measurable_const.max ((rawTailMidpoint_meas n _).min measurable_const)).sub_const μ).pow_const 2
  have ht : MemLp (coupledTailMidpoint (centeredLaw P μ) (ranks t ε) (cutoff t ε n)) 2
      (uniformSample n) := by
    unfold coupledTailMidpoint
    simpa only [div_eq_inv_mul,Pi.sub_apply,Function.comp_apply] using
      (((hr.average_lp z.cut).sub ((hl.average_lp z.cut).comp_measurePreserving (mirror_law n))).const_mul
        ((2:ℝ)⁻¹))
  let s := (uncappedEvent n (ranks t ε) (cutoff t ε n))ᶜ
  have hs : MeasurableSet s := (uncappedEvent_meas _ _ _).compl
  have hi : Integrable (s.indicator (fun _ => (4:ℝ))) (uniformSample n) :=
    (integrable_const _).indicator hs
  rw [preserved_integral (coupledReports_law hp he) hm]
  refine (integral_mono_of_nonneg (ae_of_all _ (fun _ => sq_nonneg _)) (ht.integrable_sq.add hi)
    ((sample_interior n).mono (fun _ hu => clippedTailMidpoint_sq hp he hμ z.cut hu))).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add ht.integrable_sq hi,integral_indicator hs,setIntegral_const,smul_eq_mul]
  exact add_le_add le_rfl ((mul_le_mul_of_nonneg_right z.uncappedEvent_compl_tail
    (by norm_num : 0 ≤ (4:ℝ))).trans_eq (by ring))

theorem Zone.clipping_remainder {n : ℕ} {ε t : ℝ} (z : Zone n ε t) :
    8*exp (-(ranks t ε:ℝ)/4) ≤ 6144*radius ε^2/t^6 := by
  let k : ℝ := ranks t ε
  let A := radius ε
  have hk : 0 < k := z.cut.kp
  have ht := z.tp
  have hA : 0 < A := z.ap
  have hkSq : t^2 ≤ k := z.k_low
  have htK : t^2 ≤ 2*A^2*k :=
    (div_le_iff₀ (by positivity : 0 < 2*A^2)).mp
      (show t^2/(2*A^2) ≤ k from Nat.le_ceil _) |>.trans_eq (by ring)
  have h4 : t^4 ≤ k^2 := by
    calc
      t^4 = (t^2)^2 := by ring
      _ ≤ _ := pow_le_pow_left₀ (sq_nonneg t) hkSq 2
  have ht6 : t^6 ≤ 2*A^2*k^3 := by
    calc
      t^6 = t^2*t^4 := by ring
      _ ≤ (2*A^2*k)*k^2 := mul_le_mul htK h4 (by positivity) (by positivity)
      _ = _ := by ring
  have hm : k^3 ≤ 384*exp (k/4) := by
    have he := Real.pow_div_factorial_le_exp (k/4) (by positivity) 3
    norm_num [Nat.factorial] at he
    ring_nf at he ⊢
    linarith only [he]
  change 8*exp (-k/4) ≤ 6144*A^2/t^6
  calc
    _ = 8/exp (k/4) := by
      rw [show -k/4 = -(k/4) by ring,exp_neg]
      exact (div_eq_mul_inv 8 (exp (k/4))).symm
    _ ≤ 3072/k^3 := by
      rw [div_le_div_iff₀ (exp_pos _) (by positivity)]
      linarith only [hm]
    _ ≤ _ := by
      rw [div_le_div_iff₀ (by positivity) (pow_pos ht 6)]
      nlinarith only [ht6]

end Ranks

end
end V8.RealModel
