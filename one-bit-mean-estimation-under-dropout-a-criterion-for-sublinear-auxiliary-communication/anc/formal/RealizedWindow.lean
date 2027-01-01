import OrdinaryPay
open MeasureTheory ProbabilityTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1800000
variable {K : ℝ} {U : Type*} [MeasurableSpace U] {a : Ordinary K} {j : ℕ}

/-- A realization may retain all latent randomness. The only sampling
    specification is the joint integration rule of count and test. -/
structure RealizedWindow (U : Type*) [MeasurableSpace U] (a : Ordinary K) (j : ℕ) where
  law : Measure U
  prob : IsProbabilityMeasure law
  n : U → ℕ
  T : U → ℝ
  mn : Measurable n
  mt : Measurable T
  bound : ∀ u, n u ≤ a.xs.length
  sample : ∀ g : ℕ → ℝ → ℝ, (∀ i, Continuous (g i)) →
    (∫ u, g (n u) (T u) ∂law) = ordinaryPay a (scaleAt a j) g

variable (w : RealizedWindow U a j)

theorem realized_mass (r : ℕ) (hr : r ≤ a.xs.length) :
    w.law.real {u | w.n u = r} = (atScale a j).π r := by
  have he := w.sample (fun i _ => hit r i) (fun _ => continuous_const)
  have hm : MeasurableSet {u | w.n u = r} := w.mn (measurableSet_singleton r)
  have h : (fun u => hit r (w.n u)) =
      Set.indicator {u | w.n u = r} (fun _ => (1:ℝ)) := by
    funext u
    simp [hit,Set.indicator]
  rw [h,integral_indicator hm,setIntegral_const,smul_eq_mul,mul_one,pay_mass _ _ _ hr] at he
  exact he

theorem realized_signed (r : ℕ) (hr : r ≤ a.xs.length) :
    (∫ u in {u | w.n u = r}, w.T u ∂w.law) = (atScale a j).Δ r := by
  have he := w.sample (fun i y => y*hit r i) (fun _ => continuous_id'.mul continuous_const)
  have hm : MeasurableSet {u | w.n u = r} := w.mn (measurableSet_singleton r)
  have h : (fun u => w.T u * hit r (w.n u)) = Set.indicator {u | w.n u = r} w.T := by
    funext u
    simp [hit,Set.indicator]
  rw [h,integral_indicator hm,pay_signed _ _ _ hr] at he
  exact he

def realizedZ (u : U) := countMean w.law w.n w.T (w.n u)

theorem realized_lookup (u : U) : realizedZ w u = projectionAt a j (w.n u) := by
  unfold realizedZ countMean
  rw [realized_mass w _ (w.bound u),realized_signed w _ (w.bound u)]
  rfl

theorem realized_integrable : Integrable (fun u => realizedZ w u ^ 2) w.law := by
  let _ := w.prob
  let f := fun r => ((atScale a j).Δ r / (atScale a j).π r)^2
  have hf : Measurable (fun u => f (w.n u)) := (measurable_of_countable (f:=f)).comp w.mn
  simp_rw [realized_lookup]
  apply (integrable_const (μ:=w.law) (∑ r ∈ range (a.xs.length+1), f r)).mono'
    hf.aestronglyMeasurable
  filter_upwards with u
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg (_:ℝ))]
  exact single_le_sum (f:=f) (fun r _ => sq_nonneg _)
    (mem_range.mpr (Nat.lt_succ_of_le (w.bound u)))

theorem realized_square : (∫ u, realizedZ w u ^ 2 ∂w.law) = residualMass (atScale a j) := by
  let _ := w.prob
  unfold realizedZ
  rw [projected_square _ _ _ _ w.mn w.bound]
  unfold residualMass
  change _ = ∑ r ∈ range (a.xs.length+1), (atScale a j).π r *
    ((atScale a j).Δ r/(atScale a j).π r)^2
  apply sum_congr rfl
  intro r hr
  have h := Nat.le_of_lt_succ (mem_range.mp hr)
  unfold countMean
  rw [realized_mass w r h,realized_signed w r h]

theorem realized_column {ι : Type*} [Fintype ι] (layout : ι → Ordinary K)
    (steps : ι → ℕ) (windows : ∀ i, RealizedWindow U (layout i) (steps i))
    (r : ι → ℕ)
    (pos : Measure.pi (fun i => (windows i).law) (countAtom (fun i => (windows i).n) r) ≠ 0)
    (i : ι) (hr : r i ≤ (layout i).xs.length) :
    (∫ x, (windows i).T (x i) ∂cond (Measure.pi (fun i => (windows i).law))
      (countAtom (fun i => (windows i).n) r)) = projectionAt (layout i) (steps i) (r i) := by
  let _ : ∀ i, IsProbabilityMeasure (windows i).law := fun i => (windows i).prob
  rw [projected_column _ _ _ pos i _ (windows i).mt]
  unfold countMean
  rw [realized_mass _ _ hr,realized_signed _ _ hr]
  rfl


theorem realized_test_bound :
    ∀ᵐ u ∂w.law, |w.T u| ≤ 4*K/scaleAt a j := by
  let _ := w.prob
  let B := 4*K/scaleAt a j
  let f := fun y : ℝ => min 1 (max 0 (|y|-B))
  have hc : Continuous f := continuous_const.min
    (continuous_const.max (continuous_id'.abs.sub continuous_const))
  have hf (y : ℝ) (hy : |y| ≤ B) : f y = 0 := by
    simp [f,max_eq_left (sub_nonpos.mpr hy)]
  have h := w.sample (fun _ y => f y) (fun _ => hc)
  rw [zero_outside a (scale_valid a j) f hf] at h
  have hn (y : ℝ) : 0 ≤ f y := le_min zero_le_one (le_max_left _ _)
  have hi : Integrable (fun u => f (w.T u)) w.law := by
    apply (integrable_const (μ:=w.law) (1:ℝ)).mono' (hc.measurable.comp w.mt).aestronglyMeasurable
    filter_upwards with u
    rw [Real.norm_eq_abs,Function.comp_apply,abs_of_nonneg (hn _)]
    exact min_le_left _ _
  have hz := (integral_eq_zero_iff_of_nonneg (fun u => hn _) hi).mp h
  filter_upwards [hz] with u hu
  change f (w.T u) = 0 at hu
  by_contra! hlt
  have hp : 0 < f (w.T u) := lt_min zero_lt_one
    (lt_max_of_lt_right (sub_pos.mpr hlt))
  exact hp.ne' hu

theorem realized_test_integrable : Integrable w.T w.law := by
  let _ := w.prob
  apply (integrable_const (μ:=w.law) (4*K/scaleAt a j)).mono' w.mt.aestronglyMeasurable
  simpa only [Real.norm_eq_abs] using realized_test_bound w

end Dropout

#print axioms Dropout.realized_mass
#print axioms Dropout.realized_signed
#print axioms Dropout.realized_lookup
#print axioms Dropout.realized_integrable
#print axioms Dropout.realized_square
#print axioms Dropout.realized_column
#print axioms Dropout.realized_test_bound
#print axioms Dropout.realized_test_integrable
