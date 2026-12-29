import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.GCongr
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

open Filter Topology Real
namespace Polar
noncomputable section

/- The scalar part of Section 4, with the probabilistic inputs explicit.
   D, m, retained mass r and the three moments are normalized by dimension.
   z is the covariance correction 1/(p u). -/

def quarter (d : ℝ) : ℝ := √(√d)
def eighth (d : ℝ) : ℝ := √(quarter d)

lemma le_of_sq {x y : ℝ} (hy : 0 ≤ y) (h : x^2 ≤ y^2) : x ≤ y := by
  by_contra! h'
  nlinarith

lemma below_root {d : ℝ} (hd : 0 ≤ d) (he : d ≤ 1) :
    d ≤ √d ∧ √d ≤ 1 := by
  have a := sq_sqrt hd
  have b := sqrt_nonneg d
  constructor
  · nlinarith [mul_nonneg hd (sub_nonneg.mpr he)]
  · nlinarith

lemma sharp_step {m r d D z v : ℝ} (hd : 0 ≤ d) (hz : 0 ≤ z) (hm : m ≤ 1)
    (hD : D ≤ d*(d+2)) (trim : m - 4*D ≤ r)
    (moment : v^2 ≤ 720*D) (wick : r^2 ≤ v+z) :
    m ≤ 25/4 * quarter d + √z := by
  have hq : 0 ≤ quarter d := sqrt_nonneg _
  have ht : quarter d ^ 2 = √d := sq_sqrt (sqrt_nonneg _)
  have hu : quarter d ^ 4 = d := by rw [pow_mul _ 2 2, ht, sq_sqrt hd]
  by_cases h : quarter d ≤ 4/25
  · have h1 : d ≤ 1/100 := by
      have h4 := pow_le_pow_left₀ hq h 4
      linarith only [h4,hu]
    have h2 : D ≤ 201/100*d := by nlinarith
    have hv : v ≤ (31/5)^2 * √d := by
      apply le_of_sq (by positivity)
      rw [mul_pow,sq_sqrt hd]
      linarith
    have hr : r ≤ 31/5*quarter d + √z := by
      apply le_of_sq (by positivity)
      nlinarith only [wick,hv,ht,sq_sqrt hz,mul_nonneg hq (sqrt_nonneg z)]
    have h3 := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hq h 3) hq
    rw [← pow_succ,hu] at h3
    linarith only [h3,hq,trim,hr,h2]
  · linarith [sqrt_nonneg z]

theorem gaussian_step {m r D d z c₁ c₂ c₃ : ℝ}
    (hd : 0 ≤ d) (hz : 0 ≤ z) (hm : m ≤ 1)
    (hD0 : 0 ≤ D) (hD : D ≤ d * (d+2)) (trim : m - 4*D ≤ r)
    (l1 : c₁ ≤ 6*D) (l3 : c₃ ≤ 120) (h3 : 0 ≤ c₃)
    (cs : c₂^2 ≤ c₁*c₃) (wick : r^2 ≤ c₂ + z) :
    m ≤ 25/4 * quarter d + √z := by
  apply sharp_step hd hz hm hD trim _ wick
  nlinarith only [cs,mul_le_mul l1 l3 h3 (by positivity : 0 ≤ 6*D)]

theorem backward_step {d f m z : ℝ} (hd : 0 ≤ d)
    (energy : m ≤ 25/4 * quarter d + √z) (lip : f ≤ d + √m) :
    min 1 f ≤ 3 * eighth (min 1 d) + quarter z := by
  have hq : 0 ≤ quarter z := sqrt_nonneg _
  by_cases h : d ≤ 1
  · rw [min_eq_right h]
    obtain ⟨h1,h2⟩ := below_root hd h
    obtain ⟨h3,h4⟩ := below_root (sqrt_nonneg d) h2
    have h6 : √m ≤ 5/2 * eighth d + quarter z := by
      have hp : 0 ≤ eighth d := sqrt_nonneg _
      apply sqrt_le_iff.mpr
      refine ⟨by positivity, ?_⟩
      have a : eighth d ^ 2 = quarter d := sq_sqrt (sqrt_nonneg _)
      have b : quarter z ^ 2 = √z := sq_sqrt (sqrt_nonneg _)
      nlinarith only [a, b, energy, mul_nonneg hp hq, show 0 ≤ quarter d from sqrt_nonneg _]
    by_cases hs : eighth d ≤ 1/3
    · have h7 : d ≤ eighth d / 2 := by
        have e : eighth d ^ 2 = quarter d := sq_sqrt (sqrt_nonneg _)
        have ep : 0 ≤ eighth d := sqrt_nonneg _
        change √d ≤ quarter d at h3
        nlinarith only [e,h1,h3,mul_le_mul_of_nonneg_right hs ep,ep]
      exact (min_le_right 1 f).trans (by linarith only [lip,h6,h7])
    · exact (min_le_left 1 f).trans (by linarith only [hs,hq])
  · rw [min_eq_left (le_of_not_ge h)]
    have he : eighth 1 = 1 := by simp [eighth,quarter]
    rw [he]
    exact (min_le_left 1 f).trans (by linarith)

/- Finite-error induction. err denotes (pu)^(-1/4), including the case err=0. -/
def barrier : ℕ → ℝ → ℝ
  | 0, _ => 1
  | n+1, err => (max 0 ((barrier n err - err)/3))^8

lemma eighth_pow {x : ℝ} (hx : 0 ≤ x) : (eighth x)^8 = x := by
  unfold eighth quarter
  rw [show (8:ℕ) = 2*2*2 by decide, pow_mul, pow_mul,
    sq_sqrt (sqrt_nonneg _), sq_sqrt (sqrt_nonneg _), sq_sqrt hx]

theorem finite_barrier (e : ℕ → ℝ) (err : ℝ) (n : ℕ)
    (start : e 0 = 1) (pos : ∀ i, 0 ≤ e i)
    (step : ∀ i, i < n → e i ≤ 3 * eighth (e (i+1)) + err) :
    barrier n err ≤ e n := by
  induction n with
  | zero => simp [barrier, start]
  | succ n ih =>
    have a := ih (fun i hi => step i (Nat.lt_succ_of_lt hi))
    have b := step n (Nat.lt_succ_self n)
    have c : max 0 ((barrier n err - err) / 3) ≤ eighth (e (n+1)) :=
      max_le (sqrt_nonneg _) (by linarith only [a,b])
    rw [barrier]
    exact (pow_le_pow_left₀ (le_max_left _ _) c 8).trans_eq (eighth_pow (pos _))

theorem barrier_pos (n : ℕ) : 0 < barrier n 0 := by
  induction n with
  | zero => simp [barrier]
  | succ n ih =>
    rw [barrier, sub_zero, max_eq_right (by positivity : 0 ≤ barrier n 0 / 3)]
    positivity

theorem barrier_cont (n : ℕ) : Continuous (barrier n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih =>
    exact (continuous_const.max ((ih.sub continuous_id).div_const 3)).pow 8

theorem finite_capture (e : ℕ → ℝ) (n : ℕ) (err energy capture : ℝ)
    (start : e 0 = 1) (pos : ∀ i, 0 ≤ e i)
    (step : ∀ i, i < n → e i ≤ 3 * eighth (e (i+1)) + err)
    (budget : energy ≤ 1) (polar : 2*capture ≤ 1 + energy - e n ^ 2) :
    capture ≤ 1 - (barrier n err)^2 / 2 := by
  have a := finite_barrier e err n start pos step
  have b : 0 ≤ barrier n err := by
    cases n <;> rw [barrier] <;> positivity
  nlinarith only [budget,polar,pow_le_pow_left₀ b a 2]

theorem barrier_limit {ι : Type*} {l : Filter ι} (n : ℕ)
    {err : ι → ℝ} (h : Tendsto err l (𝓝 0)) :
    Tendsto (fun i => 1 - (barrier n (err i))^2/2) l (𝓝 (1 - (barrier n 0)^2/2)) :=
  tendsto_const_nhds.sub ((((barrier_cont n).continuousAt.tendsto.comp h).pow 2).div_const 2)

/- Normalized guarantees, after the dimension and spectral limits.
   C = alpha * (1 - risk) / sqrt u. The lower construction is needed only
   for B >= 4, when s = 1 / sqrt B and sB = sqrt B. -/
theorem batch_iff {ι : Type*} {l : Filter ι}
    (u : ι → ℝ) (B : ι → ℕ) (C : ι → ℝ)
    (small : Tendsto u l (𝓝 0))
    (upper : ∀ i, C i ≤ 1)
    (gap : ∀ n i, B i ≤ n → C i ≤ 1 - (barrier n 0)^2/2)
    (construct : ∀ i, 4 ≤ B i →
      (1 - 2*u i - exp (-(√(B i : ℝ)/2))) / √(1 + (√(B i : ℝ))⁻¹) ≤ C i) :
    Tendsto C l (𝓝 1) ↔ Tendsto B l atTop := by
  constructor
  · intro hc
    refine tendsto_atTop.2 (fun n => ?_)
    have pos := barrier_pos n
    have h : 1 - (barrier n 0)^2/2 < 1 := by nlinarith
    filter_upwards [hc.eventually (lt_mem_nhds h)] with i hi
    exact le_of_not_ge (fun h' => (not_lt_of_ge (gap n i h')) hi)
  · intro hb
    have hr : Tendsto (fun i => √(B i : ℝ)) l atTop :=
      tendsto_sqrt_atTop.comp (tendsto_natCast_atTop_atTop.comp hb)
    have ht : Tendsto (fun i => exp (-(√(B i : ℝ)/2))) l (𝓝 0) :=
      tendsto_exp_neg_atTop_nhds_zero.comp (hr.atTop_div_const (by norm_num : (0:ℝ)<2))
    have hn : Tendsto (fun i => 1 - 2*u i - exp (-(√(B i : ℝ)/2))) l (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).sub (small.const_mul 2)).sub ht
    have hd : Tendsto (fun i => √(1 + (√(B i : ℝ))⁻¹)) l (𝓝 1) := by
      simpa using ((tendsto_const_nhds (x := (1:ℝ))).add hr.inv_tendsto_atTop).sqrt
    have hlim := hn.div hd (by norm_num : (1:ℝ) ≠ 0)
    rw [div_one] at hlim
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlim tendsto_const_nhds
      ((hb.eventually (eventually_ge_atTop 4)).mono (fun i hi => construct i hi))
      (Eventually.of_forall upper)

end
end Polar

#print axioms Polar.le_of_sq
#print axioms Polar.below_root
#print axioms Polar.sharp_step
#print axioms Polar.gaussian_step
#print axioms Polar.backward_step
#print axioms Polar.eighth_pow
#print axioms Polar.finite_barrier
#print axioms Polar.barrier_pos
#print axioms Polar.barrier_cont
#print axioms Polar.finite_capture
#print axioms Polar.barrier_limit
#print axioms Polar.batch_iff
