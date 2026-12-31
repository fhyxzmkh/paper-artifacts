import V8Math.OrderMidpoint

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 120000

namespace V8.RealModel
noncomputable section
namespace Ranks

variable {n k : ℕ} {τ K : ℝ} {f g : ℝ → ℝ}

/-- The two contributions from one uniform draw, with the sign of the lower tail reversed. -/
def pairedExcess (τ : ℝ) (f g : ℝ → ℝ) (u : ℝ) : ℝ :=
  excess f τ u-excess g τ (complement u)

private theorem pairedExcess_lp (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) :
    MemLp (pairedExcess τ f g) 2 uniformCoin :=
  (hf.excess_lp h.tp h.upper).sub ((hg.excess_lp h.tp h.upper).comp_measurePreserving complement_law)

theorem pairedExcess_second (h : Cut n k τ) (hτ : τ ≤ 1/2)
    (hf : LogLip f K) (hg : LogLip g K) :
    (∫ u, pairedExcess τ f g u ^ 2 ∂uniformCoin) =
      (∫ u, excess f τ u ^ 2 ∂uniformCoin) + (∫ u, excess g τ u ^ 2 ∂uniformCoin) := by
  have ha := (hf.excess_lp h.tp h.upper).integrable_sq
  have hb : Integrable (fun u => excess g τ (complement u)^2) uniformCoin :=
    ((hg.excess_lp h.tp h.upper).comp_measurePreserving complement_law).integrable_sq
  have hm := (excess_meas τ hg.meas).pow_const (2:ℕ)
  have hmap := integral_map complement_law.aemeasurable hm.aestronglyMeasurable
  rw [complement_law.map_eq] at hmap
  calc
    _ = ∫ u, excess f τ u ^ 2 + excess g τ (complement u) ^ 2 ∂uniformCoin := by
      apply integral_congr_ae
      filter_upwards [coin_interior] with u hu
      rcases le_total τ u with hua | hua
      · rw [pairedExcess,hf.high h.tp hua]
        ring
      · have huc : τ ≤ complement u := by unfold complement; linarith only [hτ,hua]
        rw [pairedExcess,hg.high h.tp huc]
        ring
    _ = _ := by
      rw [integral_add ha hb,← hmap]

private theorem variance_sampleSum {D : ℝ → ℝ} (hD : MemLp D 2 uniformCoin) :
    variance (sampleSum (n:=n) D) (uniformSample n) = n * variance D uniformCoin := by
  have hv := variance_sum_pi (μ := fun _ : Fin n => uniformCoin) (X := fun _ => D) (fun _ => hD)
  simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] at hv
  have e : sampleSum (n:=n) D = ∑ i : Fin n, fun y : Reports n => D (y i) := by
    funext y
    simp [sampleSum,Finset.sum_apply]
  rw [e,uniformSample,hv]

theorem midpointProxy_variance (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) :
    variance (midpointProxy k τ f g) (uniformSample n) =
      n/(4*(k:ℝ)^2) * variance (pairedExcess τ f g) uniformCoin := by
  let D := pairedExcess τ f g
  have he : midpointProxy (n:=n) k τ f g =
      fun y => (f τ-g τ)/2 + sampleSum D y * (2*(k:ℝ))⁻¹ := by
    funext y
    unfold midpointProxy approx D pairedExcess sampleSum complement mirror
    simp only [Finset.sum_sub_distrib]
    have hk := h.kp.ne'
    field_simp
    ring
  have hd : MemLp (sampleSum (n:=n) D) 2 (uniformSample n) :=
    memLp_finsetSum _ fun i _ => copy_lp (pairedExcess_lp h hf hg) i
  rw [he,variance_const_add (hd.mul_const _).aestronglyMeasurable,
    variance_mul_const,variance_sampleSum (pairedExcess_lp h hf hg)]
  have hk := h.kp.ne'
  field_simp
  ring

theorem midpointProxy_variance_le (h : Cut n k τ) (hτ : τ ≤ 1/2)
    (hf : LogLip f K) (hg : LogLip g K) :
    variance (midpointProxy k τ f g) (uniformSample n) ≤
      (n/(4*(k:ℝ)^2))*((∫ u, excess f τ u ^ 2 ∂uniformCoin) +
        (∫ u, excess g τ u ^ 2 ∂uniformCoin)) := by
  rw [midpointProxy_variance h hf hg]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hv := variance_le_expectation_sq (μ:=uniformCoin)
    (pairedExcess_lp h hf hg).aestronglyMeasurable
  simpa only [Pi.pow_apply,pairedExcess_second h hτ hf hg] using hv

private theorem variance_add_sqrt_le {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) :
    variance (X+Y) μ ≤ (sqrt (variance X μ)+sqrt (variance Y μ))^2 := by
  have hX' : MemLp (fun x => X x-∫ y, X y ∂μ) 2 μ := hX.sub (memLp_const _)
  have hY' : MemLp (fun x => Y x-∫ y, Y y ∂μ) 2 μ := hY.sub (memLp_const _)
  have hc := integral_cauchy hX' hY'
  change |covariance X Y μ| ≤ _ at hc
  rw [← variance_eq_integral hX.aemeasurable,← variance_eq_integral hY.aemeasurable] at hc
  rw [variance_add hX hY]
  nlinarith only [(le_abs_self (covariance X Y μ)).trans hc,Real.sq_sqrt (variance_nonneg X μ),
    Real.sq_sqrt (variance_nonneg Y μ)]

private theorem variance_of_approximation {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X Y : Ω → ℝ} {E : ℝ}
    (hX : MemLp X 2 μ) (hY : MemLp Y 2 μ) (hE : 0 ≤ E)
    (hcost : (∫ y, ((Y-X) y)^2 ∂μ) ≤ E^2) :
    variance Y μ ≤ (sqrt (variance X μ)+E)^2 := by
  have hD : MemLp (Y-X) 2 μ := hY.sub hX
  have hvar : variance (Y-X) μ ≤ E^2 :=
    (variance_le_expectation_sq hD.aestronglyMeasurable).trans hcost
  have hr : sqrt (variance (Y-X) μ) ≤ E := (sqrt_le_sqrt hvar).trans_eq (sqrt_sq hE)
  have he : X+(Y-X) = Y := by
    funext y
    simp only [Pi.add_apply,Pi.sub_apply]
    abel
  have hb := variance_add_sqrt_le hX hD
  rw [he] at hb
  exact hb.trans (pow_le_pow_left₀ (add_nonneg (sqrt_nonneg _) (sqrt_nonneg _))
    (add_le_add le_rfl hr) 2)

private theorem midpointProxy_lp (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) :
    MemLp (midpointProxy k τ f g) 2 (uniformSample n) := by
  have hh := (hg.approx_lp h).comp_measurePreserving (mirror_law n)
  change MemLp (fun y => (approx k f τ y-approx k g τ (mirror y))/2) 2 (uniformSample n)
  simp_rw [div_eq_mul_inv]
  exact ((hf.approx_lp h).sub hh).mul_const ((2:ℝ)⁻¹)

theorem tailMidpoint_variance_le (h : Cut n k τ) (hf : LogLip f K) (hg : LogLip g K) :
    variance (tailMidpoint k f g) (uniformSample n) ≤
      (sqrt (variance (midpointProxy k τ f g) (uniformSample n)) + 6*K/k)^2 := by
  have hE : 0 ≤ 6*K/(k:ℝ) := by
    have hk := hf.nn
    positivity
  have swap_sq (a b : ℝ) : (a-b)^2 = (b-a)^2 := by ring
  refine variance_of_approximation (midpointProxy_lp h hf hg) (tailMidpoint_lp h hf hg) hE ?_
  calc
    _ = ∫ y, (midpointProxy k τ f g y-tailMidpoint k f g y)^2 ∂uniformSample n := by
      apply integral_congr_ae
      exact ae_of_all _ fun y => swap_sq _ _
    _ ≤ 36*(K/k)^2 := midpointProxy_cost h hf hg
    _ = _ := by ring

end Ranks
end
end V8.RealModel

