import Products
import Empirical

set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper MeasureTheory
namespace Comparison
variable {n T : ℕ} {Q : Channel T} {m r e : ℝ}

/-- The comparison is imposed only on the released counts. -/
structure Witness (Q : Channel T) (n : ℕ) (m r e : ℝ) where
  t : Fin T
  b : Row T → ℝ
  z : Row T → ℝ
  env : Envelope b z m
  scale : 0 < r
  close : ∀ θ ∈ Set.Icc (-1 : ℝ) 1, ∃ a : Input t (r*θ),
    TV (pushMass (@counts n T) (iid (law b z θ))) (pushMass counts (obs Q a)) ≤ e

lemma risk_transfer (w : Witness Q n m r e) (hn : 0 < n) {ρ : ℝ} (hp : 0 < ρ)
    (d : JointDecoder n T) :
    ∃ f : Fin (n+1) → ℝ, (∀ k, f k ∈ Set.Icc (-1:ℝ) 1) ∧
      ∀ θ ∈ Set.Icc (-1:ℝ) 1,
       ∑ k, Score.observedMass n m θ k * (f k-θ)^2 ≤
        (4*(1+ρ)*worstLoss Q d + (1+ρ⁻¹)/n)/r^2 + 8*e := by
  let g (k : Counts n T) := localizedSignClip 1 ((2*d w.t k-1)/r)
  obtain ⟨f,hf⟩ := coins w.env (fun y : Paper.Matrix n T => g (counts y))
  refine ⟨fun k => localizedSignClip 1 (fiberMean f k),
    fun k => localizedSignClip_mem zero_le_one _,?_⟩
  intro θ ht
  obtain ⟨a,ha⟩ := w.close θ ht
  have htv := finite_bounded_loss_TV_le (pushMass (@counts n T) (iid (law w.b w.z θ)))
    (pushMass counts (obs Q a)) (fun k => (g k-θ)^2) (by norm_num : (0:ℝ) ≤ 4)
    (fun k => signedSquare_loss_bound (localizedSignClip_mem zero_le_one _) ht)
  rw [sum_pushMass_expectation,sum_pushMass_expectation] at htv
  have hr := w.scale
  have hobs (y : Paper.Matrix n T) : 0 ≤ obs Q a y :=
    Finset.prod_nonneg fun i _ => Finset.sum_nonneg fun x _ => mul_nonneg (a.nn x) (Q.nonneg _ _)
  have hpoint (y : Paper.Matrix n T) : obs Q a y * (g (counts y) - θ)^2 ≤
      obs Q a y * (2*d w.t (counts y)-1-r*θ)^2 / r^2 := by
    refine (mul_le_mul_of_nonneg_left (localizedSignClip_squared ht _) (hobs y)).trans_eq ?_
    field_simp
  refine (compress f m θ (coin_ok w.env ht) ht).trans ((hf θ ht).trans (htv.trans ?_))
  refine add_le_add ((Finset.sum_le_sum fun y _ => hpoint y).trans ?_) ?_
  · rw [← Finset.sum_div]
    exact div_le_div_of_nonneg_right (input_bound Q a hp hn d) (sq_nonneg _)
  · linarith only [ha]

def Hard (n : ℕ) (m L : ℝ) := ∀ f : Fin (n+1) → ℝ,
  (∀ k, f k ∈ Set.Icc (-1:ℝ) 1) → ∀ U : ℝ,
    (∀ θ ∈ Set.Icc (-1:ℝ) 1, ∑ k, Score.observedMass n m θ k * (f k-θ)^2 ≤ U) → L ≤ U

theorem lower (w : Witness Q n m r e) (hn : 0 < n) {ρ L : ℝ}
    (hp : 0 < ρ) (hL : Hard n m L) :
    (r^2 * (L - 8*e) - (1+ρ⁻¹)/n) / (4*(1+ρ)) ≤ jointRisk n Q := by
  apply le_ciInf
  intro d
  obtain ⟨f,hf,h⟩ := risk_transfer w hn hp d
  have a := sub_le_iff_le_add.mpr (hL f hf _ h)
  rw [le_div_iff₀ (pow_pos w.scale 2)] at a
  rw [div_le_iff₀ (by positivity : 0 < 4*(1+ρ))]
  change _ ≤ worstLoss Q d * _
  linarith only [a]

theorem gaussian (hn : 0 < n) {τ : ℝ}
    (ht : ∀ θ ∈ Set.Icc (-1:ℝ) 1, signCountNormalL1 n (fun _ => m*θ) ≤ τ) :
    Hard n m (normalMinimax (Real.sqrt n*m) - 4*τ) := by
  intro f hf U h
  linarith only [normalMinimax_lower_of_population_count_rule hn m U τ f hf ht h]

theorem information (n : ℕ) (hm : 0 ≤ m) (h1 : m < 1) :
    Hard n m ((n*m^2/(1-m^2)+Real.pi^2)⁻¹) := by
  intro kdec _ U hBound
  let a : ℝ := 1
  have ha : 0 < a := zero_lt_one
  have hma : m*a < 1 := by simpa [a] using h1
  have hBayes : Score.localizedBayesRisk n a m kdec ≤ U := by
    have hA : IntervalIntegrable (fun θ => Score.priorAmplitude a θ^2) volume (-a) a :=
      ((Score.continuous_priorAmplitude a).pow 2).intervalIntegrable _ _
    have hg : Continuous (fun θ => ∑ k, Score.observedMass n m θ k * (kdec k-θ)^2) := by
      apply continuous_finsetSum Finset.univ
      intro k _
      unfold Score.observedMass ScalarRisk.binomialCountMass
      fun_prop
    have hInt : IntervalIntegrable (fun θ => Score.priorAmplitude a θ^2 *
        (∑ k, Score.observedMass n m θ k * (kdec k-θ)^2)) volume (-a) a :=
      (((Score.continuous_priorAmplitude a).pow 2).mul hg).intervalIntegrable _ _
    rw [Score.localizedBayesRisk_eq_weighted]
    calc
      _ ≤ ∫ θ in -a..a, Score.priorAmplitude a θ^2 * U :=
        intervalIntegral.integral_mono_on (by linarith) hInt (hA.mul_const U)
          (fun θ hθ' => mul_le_mul_of_nonneg_left (hBound θ hθ') (sq_nonneg _))
      _ = U := by
        rw [intervalIntegral.integral_mul_const, Score.integral_priorAmplitude_sq ha, one_mul]
  simpa only [a,one_pow,mul_one,div_one] using
    (Score.localizedBayesRisk_lower n ha hm hma kdec).trans hBayes

#print axioms lower
#print axioms gaussian
#print axioms information
end Comparison
