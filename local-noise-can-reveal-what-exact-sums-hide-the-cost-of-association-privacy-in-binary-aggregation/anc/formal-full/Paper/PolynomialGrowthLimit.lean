import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Filter Topology
open scoped BoundedContinuousFunction

theorem abs_pow_le_one_add_abs_pow (x : ℝ) {i d : ℕ} (h : i ≤ d) :
    |x|^i ≤ 1+|x|^d := by
  by_cases hx : |x| ≤ 1
  · calc
      _ ≤ (1 : ℝ)^i := pow_le_pow_left₀ (abs_nonneg _) hx _
      _ ≤ _ := by simp [pow_nonneg (abs_nonneg x)]
  · exact (pow_le_pow_right₀ (le_of_not_ge hx) h).trans (le_add_of_nonneg_left zero_le_one)

theorem integrable_of_polynomial_growth {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ}
    (hg : Continuous g) {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ x, |g x| ≤ C*(1+|x|^d))
    (hp : Integrable (fun x : ℝ => |x|^(d+1)) μ) : Integrable g μ := by
  have H : Integrable (fun x : ℝ => C*(2+|x|^(d+1))) μ :=
    ((integrable_const (2 : ℝ)).add hp).const_mul C
  refine H.mono' hg.aestronglyMeasurable (Filter.Eventually.of_forall fun x => ?_)
  rw [Real.norm_eq_abs]
  exact (hbound x).trans (mul_le_mul_of_nonneg_left
    (by linarith [abs_pow_le_one_add_abs_pow x (i := d) (d := d+1) (Nat.le_succ d)]) hC)

private def clipInterval (a x : ℝ) : ℝ := max (-a) (min a x)

private theorem clipInterval_abs_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |clipInterval a x| ≤ a := by
  unfold clipInterval
  exact abs_le.mpr ⟨le_max_left _ _,max_le (by linarith) (min_le_left _ _)⟩

private theorem clipInterval_eq_of_abs_le {a x : ℝ} (hx : |x| ≤ a) : clipInterval a x = x := by
  obtain ⟨h₁,h₂⟩ := abs_le.mp hx
  rw [clipInterval,min_eq_right h₂,max_eq_right h₁]

private theorem clipInterval_abs_le_abs {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    |clipInterval a x| ≤ |x| := by
  by_cases hx : |x| ≤ a
  · rw [clipInterval_eq_of_abs_le hx]
  · exact (clipInterval_abs_le ha x).trans (le_of_not_ge hx)

private theorem abs_growth_clip_error {g : ℝ → ℝ} {C : ℝ} (hC : 0 ≤ C) (d : ℕ)
    (hbound : ∀ x, |g x| ≤ C*(1+|x|^d)) {a : ℝ} (ha : 1 ≤ a) (x : ℝ) :
    |g x-g (clipInterval a x)| ≤ (4*C/a)*|x|^(d+1) := by
  have ha₀ := zero_lt_one.trans_le ha
  by_cases h : |x| ≤ a
  · rw [clipInterval_eq_of_abs_le h,sub_self,abs_zero]
    positivity
  · have hx : a ≤ |x| := le_of_not_ge h
    have hx' : 1 ≤ |x| := ha.trans hx
    have hz : |clipInterval a x|^d ≤ |x|^d := pow_le_pow_left₀ (abs_nonneg _)
      (clipInterval_abs_le_abs ha₀.le x) _
    calc
      _ ≤ |g x|+|g (clipInterval a x)| := abs_sub _ _
      _ ≤ (4*C)*|x|^d := by
        nlinarith [hbound x,hbound (clipInterval a x),
          mul_le_mul_of_nonneg_left hz hC,
          mul_le_mul_of_nonneg_left (one_le_pow₀ hx' (n := d)) hC]
      _ ≤ _ := by
        rw [div_mul_eq_mul_div]
        apply (le_div_iff₀ ha₀).2
        rw [pow_succ]
        nlinarith [mul_le_mul_of_nonneg_left hx
          (mul_nonneg (show 0 ≤ 4*C by positivity) (pow_nonneg (abs_nonneg x) d))]

/-- Weak probability convergence controls all fixed continuous observables
of polynomial growth under a common bound at one higher order. -/
theorem tendsto_integral_of_polynomial_growth {ι : Type*} {u : Filter ι}
    {μ : ι → ProbabilityMeasure ℝ} {ν : ProbabilityMeasure ℝ} (hμ : Tendsto μ u (𝓝 ν))
    {g : ℝ → ℝ} (hg : Continuous g) {C B : ℝ} (hC : 0 ≤ C) (hB : 0 ≤ B) (d : ℕ)
    (hbound : ∀ x, |g x| ≤ C*(1+|x|^d))
    (hint : ∀ i, Integrable (fun x : ℝ => |x|^(d+1)) (μ i))
    (hint' : Integrable (fun x : ℝ => |x|^(d+1)) ν)
    (hμB : ∀ i, (∫ x : ℝ, |x|^(d+1) ∂(μ i : Measure ℝ)) ≤ B)
    (hνB : (∫ x : ℝ, |x|^(d+1) ∂(ν : Measure ℝ)) ≤ B) :
    Tendsto (fun i => ∫ x, g x ∂(μ i : Measure ℝ)) u (𝓝 (∫ x, g x ∂(ν : Measure ℝ))) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  let a := 12*C*B/ε+1
  have ha : 1 ≤ a := by unfold a; apply le_add_of_nonneg_left; positivity
  have ha₀ := zero_lt_one.trans_le ha
  let G (x : ℝ) := g (clipInterval a x)
  have hg' : Continuous G := hg.comp (by
    unfold clipInterval
    fun_prop)
  have hG (x : ℝ) : |G x| ≤ C*(1+a^d) :=
    (hbound _).trans (mul_le_mul_of_nonneg_left
      (add_le_add_right (pow_le_pow_left₀ (abs_nonneg _) (clipInterval_abs_le ha₀.le x) d) _) hC)
  let F : ℝ →ᵇ ℝ := BoundedContinuousFunction.mkOfBound ⟨G,hg'⟩ (2*C*(1+a^d)) (by
    intro x y
    rw [Real.dist_eq]
    change |G x-G y| ≤ _
    exact (abs_sub _ _).trans (by linarith [hG x,hG y]))
  let δ := (4*C/a)*B
  have hδε : δ < ε/3 := by
    unfold δ
    rw [div_mul_eq_mul_div]
    apply (div_lt_iff₀ ha₀).2
    have he : ε*a = 12*C*B+ε := by
      unfold a
      rw [mul_add,mul_one,mul_comm ε,div_mul_cancel₀ _ hε.ne']
    nlinarith
  have hclose (m : Measure ℝ) [IsFiniteMeasure m]
      (hm : Integrable (fun x : ℝ => |x|^(d+1)) m)
      (hmB : (∫ x : ℝ, |x|^(d+1) ∂m) ≤ B) :
      dist (∫ x, g x ∂m) (∫ x, F x ∂m) ≤ δ := by
    have hgi := integrable_of_polynomial_growth hg hC d hbound hm
    have hFi : Integrable (fun x => F x) m := F.integrable (μ := m)
    rw [dist_eq_norm,← integral_sub hgi hFi]
    calc
      _ ≤ ∫ x, ‖g x-F x‖ ∂m := norm_integral_le_integral_norm _
      _ ≤ ∫ x, (4*C/a)*|x|^(d+1) ∂m :=
        integral_mono (hgi.sub hFi).norm (hm.const_mul _) (fun x => by
          change ‖g x-G x‖ ≤ _
          rw [Real.norm_eq_abs]
          exact abs_growth_clip_error hC d hbound ha x)
      _ ≤ _ := by
        unfold δ
        rw [integral_const_mul]
        exact mul_le_mul_of_nonneg_left hmB (by positivity)
  have hT := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hμ) F
  filter_upwards [(Metric.tendsto_nhds.mp hT) (ε/3) (by positivity)] with i hi
  have hleft := hclose (μ i) (hint i) (hμB i)
  have hright := hclose ν hint' hνB
  have h₁ := dist_triangle (∫ x, g x ∂(μ i : Measure ℝ)) (∫ x, F x ∂(μ i : Measure ℝ))
    (∫ x, g x ∂(ν : Measure ℝ))
  have h₂ := dist_triangle (∫ x, F x ∂(μ i : Measure ℝ)) (∫ x, F x ∂(ν : Measure ℝ))
    (∫ x, g x ∂(ν : Measure ℝ))
  rw [dist_comm (∫ x, F x ∂(ν : Measure ℝ)) (∫ x, g x ∂(ν : Measure ℝ))] at h₂
  linarith

end Paper

