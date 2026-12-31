import V8Math.OrderInverse

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section
namespace Ranks

/-- A lower bound on the chance of belonging to the first k ranks. -/
theorem chance_below_leading (n : ℕ) {k : ℕ} (hk : 0 < k) {x : ℝ}
    (hx : x ∈ Icc 0 1) : 1 - (n:ℝ)*x/k ≤ chance n (Iio k) x := by
  let F := (Iio x).indicator (fun _ : ℝ => (1:ℝ))
  have hFi : Integrable F uniformCoin := (integrable_const _).indicator measurableSet_Iio
  have hF : (∫ u, F u ∂uniformCoin) = x := by
    rw [integral_indicator measurableSet_Iio,setIntegral_const,smul_eq_mul,coin_prob hx,mul_one]
  have hf : (fun y : Reports n => (below y x:ℝ)) = sampleSum F := by
    funext y
    simp only [below,sampleSum,Nat.cast_sum,F]
    apply Finset.sum_congr rfl
    intro i _
    by_cases hi : y i < x <;> simp [hi]
  have hi := (sample_mean (n:=n) hFi).1
  have hmean := (sample_mean (n:=n) hFi).2
  rw [← hf,hF] at hmean
  rw [← hf] at hi
  have hmarkov := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun _ => Nat.cast_nonneg _) hi (k:ℝ)
  have he : {y : Reports n | (k:ℝ) ≤ (below y x:ℝ)} = (event n (Iio k) x)ᶜ := by
    ext y
    simp [event,not_lt]
  rw [hmean,he,measureReal_compl (event_meas _ _ _),probReal_univ] at hmarkov
  have hkn : 0 < (k:ℝ) := by exact_mod_cast hk
  have hc : 1-chance n (Iio k) x ≤ (n:ℝ)*x/k :=
    (le_div_iff₀ hkn).mpr (by simpa only [chance,mul_comm] using hmarkov)
  linarith only [hc]

theorem rankMean_weighted (n k : ℕ) {f : ℝ → ℝ} (mf : Measurable f)
    (hf : Integrable f uniformCoin) :
    rankMean (n+1) k f = ((n:ℝ)+1)/k * ∫ x, f x * chance n (Iio k) x ∂uniformCoin := by
  classical
  have he : total (n:=n+1) k f = chosen (Iio k) f := by
    funext y
    unfold total chosen
    apply Finset.sum_congr rfl
    intro i _
    simp only [entry,mem_Iio]
    split <;> simp
  unfold rankMean average
  rw [integral_div,he,(chosen_stats n (Iio k) mf hf).2]
  ring

theorem LogLip.coin_lp {f : ℝ → ℝ} {K : ℝ} (hf : LogLip f K) : MemLp f 2 uniformCoin := by
  have he : MemLp (fun x => excess f 1 x+f 1) 2 uniformCoin :=
    (hf.excess_lp (show (0:ℝ) < 1 by norm_num) le_rfl).add (memLp_const (f 1))
  refine MemLp.ae_eq ?_ he
  filter_upwards [coin_interior] with x hx
  rw [hf.low hx.1 hx.2.le,sub_add_cancel]

private theorem coin_interval_real {a b : ℝ} (ha : 0 ≤ a) (hab : a ≤ b) (hb : b ≤ 1) :
    uniformCoin.real (Ioc a b) = b-a := by
  rw [uniform_interval,Measure.real_def,Measure.restrict_apply measurableSet_Ioc,
    inter_eq_left.mpr (Ioc_subset_Ioc ha hb),Real.volume_Ioc,
    ENNReal.toReal_ofReal (sub_nonneg.mpr hab)]

/-- Close agreement of the expected upper ranks forces close agreement of the
underlying decreasing functions at each point of a compact range of scaled ranks. -/
theorem rankMean_gap_local {n k : ℕ} {τ K : ℝ} {f g : ℝ → ℝ}
    (h : Cut (n+1) k τ) (hf : LogLip f K) (hg : LogLip g K)
    (hfg : ∀ y, 0 < y → f y ≤ g y) {x ρ σ : ℝ} (hx : x ∈ Ioc 0 τ)
    (hρ : 0 < ρ) (hρσ : ρ < σ) (hσ : σ < 1) :
    (((n:ℝ)+1)/k)*((1-σ)*max (g x-f x-K*(-log ρ)) 0)*((σ-ρ)*x) ≤
      rankMean (n+1) k g-rankMean (n+1) k f := by
  let w := chance n (Iio k)
  let D := fun y => (g y-f y)*w y
  let J := Ioc (ρ*x) (σ*x)
  let L := (1-σ)*max (g x-f x-K*(-log ρ)) 0
  have hiF := hf.coin_lp.integrable one_le_two
  have hiG := hg.coin_lp.integrable one_le_two
  have hw := chance_meas n (Iio k)
  have hw_norm : ∀ᵐ y ∂uniformCoin, ‖w y‖ ≤ 1 :=
    ae_of_all _ fun y => by
      rw [Real.norm_eq_abs,abs_of_nonneg (chance_range n (Iio k) y).1]
      exact (chance_range n (Iio k) y).2
  have hD : Integrable D uniformCoin := (hiG.sub hiF).mul_bdd hw.aestronglyMeasurable hw_norm
  have hDw : ∀ᵐ y ∂uniformCoin, J.indicator (fun _ => L) y ≤ D y := by
    filter_upwards [coin_interior] with y hy
    by_cases hJ : y ∈ J
    · rw [indicator_of_mem hJ]
      have hyx : y ≤ x := hJ.2.trans (mul_le_of_le_one_left hx.1.le hσ.le)
      have hlog := log_le_log (mul_pos hρ hx.1) hJ.1.le
      rw [Real.log_mul hρ.ne' hx.1.ne'] at hlog
      have hdiff := hf.diff hy.1 hyx
      have hgap : max (g x-f x-K*(-log ρ)) 0 ≤ g y-f y := by
        apply max_le
        · have he := mul_le_mul_of_nonneg_left
            (show log x-log y ≤ -log ρ by linarith only [hlog]) hf.nn
          have hg' := hg.anti hy.1 hyx
          linarith only [hdiff,he,hg']
        · exact sub_nonneg.mpr (hfg y hy.1)
      have hmul : y ≤ σ*τ := hJ.2.trans (mul_le_mul_of_nonneg_left hx.2 (hρ.trans hρσ).le)
      have hsize := h.size
      push_cast at hsize
      have hdiv : (n:ℝ)*y/k ≤ σ := by
        apply (div_le_iff₀ h.kp).mpr
        calc
          (n:ℝ)*y ≤ ((n:ℝ)+1)*y := mul_le_mul_of_nonneg_right (by norm_num) hy.1.le
          _ ≤ ((n:ℝ)+1)*(σ*τ) := mul_le_mul_of_nonneg_left hmul (by positivity)
          _ = σ*k := by rw [hsize]; ring
      have hchance := chance_below_leading n h.pos (Ioo_subset_Icc_self hy)
      have hwlow : 1-σ ≤ w y := by dsimp [w]; linarith only [hdiv,hchance]
      calc
        L ≤ w y * (g y-f y) := mul_le_mul hwlow hgap (le_max_right _ _) (by linarith)
        _ = D y := mul_comm _ _
    · rw [indicator_of_notMem hJ]
      exact mul_nonneg (sub_nonneg.mpr (hfg y hy.1)) (chance_range n (Iio k) y).1
  have hiJ : MeasurableSet J := measurableSet_Ioc
  have hI := integral_mono_ae ((integrable_const L).indicator hiJ) hD hDw
  rw [integral_indicator hiJ,setIntegral_const,smul_eq_mul,mul_comm _ L] at hI
  have ha : 0 ≤ ρ*x := (mul_pos hρ hx.1).le
  have hb : ρ*x ≤ σ*x := mul_le_mul_of_nonneg_right hρσ.le hx.1.le
  have hbu : σ*x ≤ 1 := (mul_le_of_le_one_left hx.1.le hσ.le).trans (hx.2.trans h.upper)
  change L * uniformCoin.real (Ioc (ρ*x) (σ*x)) ≤ ∫ y, D y ∂uniformCoin at hI
  rw [coin_interval_real ha hb hbu,← sub_mul] at hI
  have kG := hiG.mul_bdd hw.aestronglyMeasurable hw_norm
  have kF := hiF.mul_bdd hw.aestronglyMeasurable hw_norm
  rw [rankMean_weighted n k hg.meas hiG,rankMean_weighted n k hf.meas hiF,← mul_sub,
    ← integral_sub kG kF]
  simp_rw [← sub_mul]
  have hmul := mul_le_mul_of_nonneg_left hI (show 0 ≤ ((n:ℝ)+1)/k by positivity)
  simpa only [L,D,w,mul_assoc] using hmul

/-- On a compact range of normalized tail probabilities, the loss of expected
rank average bounds the pointwise deficit. -/
theorem rankMean_gap_compact {n k : ℕ} {τ K : ℝ} {f g : ℝ → ℝ}
    (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K)
    (hfg : ∀ y, 0 < y → f y ≤ g y) {a x ρ σ : ℝ}
    (ha : 0 < a) (hx : x ∈ Icc (a*τ) τ)
    (hρ : 0 < ρ) (hρσ : ρ < σ) (hσ : σ < 1) :
    ((1-σ)*(σ-ρ)*a)*max (g x-f x-K*(-log ρ)) 0 ≤
      rankMean n k g-rankMean n k f := by
  cases n with
  | zero => exact (Nat.not_lt_zero _ (h.pos.trans_le h.le)).elim
  | succ n =>
    have hx' : x ∈ Ioc 0 τ := ⟨(mul_pos ha h.tp).trans_le hx.1,hx.2⟩
    have hh := rankMean_gap_local h hf hg hfg hx' hρ hρσ hσ
    let L := max (g x-f x-K*(-log ρ)) 0
    have hL : 0 ≤ L := le_max_right _ _
    have hc : 0 ≤ (1-σ)*L := mul_nonneg (sub_nonneg.mpr hσ.le) hL
    have hd0 : 0 ≤ σ-ρ := sub_nonneg.mpr hρσ.le
    have hSize : ((n:ℝ)+1)/k*τ = 1 := by
      have hSize := h.size
      push_cast at hSize
      field_simp [h.kp.ne']
      linarith only [hSize]
    calc
      ((1-σ)*(σ-ρ)*a)*L = (((n:ℝ)+1)/k)*((1-σ)*L)*((σ-ρ)*(a*τ)) := by
        rw [show (((n:ℝ)+1)/k)*((1-σ)*L)*((σ-ρ)*(a*τ)) =
            (((n:ℝ)+1)/k*τ)*(((1-σ)*(σ-ρ)*a)*L) by ring,hSize,one_mul]
      _ ≤ (((n:ℝ)+1)/k)*((1-σ)*L)*((σ-ρ)*x) :=
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hx.1 hd0)
          (mul_nonneg (by positivity) hc)
      _ ≤ _ := hh

end Ranks
end
end V8.RealModel

