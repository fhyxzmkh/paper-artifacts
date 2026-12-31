import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1400000

namespace V8.RealModel
noncomputable section

/-- Standard Gaussian density and its open upper tail. -/
def phi : ℝ → ℝ := gaussianPDFReal 0 1
def Q (x : ℝ) : ℝ := ∫ u in Ioi x, phi u
def H (x : ℝ) := phi x / Q x

theorem phi_eq (x : ℝ) : phi x = (Real.sqrt (2*π))⁻¹ * Real.exp (-x^2/2) := by
  simp [phi, gaussianPDFReal_def]

theorem phi_pos (x : ℝ) : 0 < phi x :=
  gaussianPDFReal_pos 0 1 x one_ne_zero

theorem int_phi : Integrable phi := integrable_gaussianPDFReal 0 1

theorem dphi (x : ℝ) : HasDerivAt phi (-(x * phi x)) x := by
  have e : phi = fun y => (Real.sqrt (2*π))⁻¹ * Real.exp (-y^2/2) := funext phi_eq
  rw [e]
  convert (((((hasDerivAt_id' x).pow 2).neg).div_const 2).exp.const_mul
    (Real.sqrt (2*π))⁻¹) using 1
  norm_num
  ring

theorem phi_cont : Continuous phi := continuous_iff_continuousAt.mpr fun x =>
  (dphi x).continuousAt

theorem Q_add (a b : ℝ) : (∫ x in a..b, phi x) + Q b = Q a :=
  intervalIntegral.integral_interval_add_Ioi int_phi.integrableOn int_phi.integrableOn

theorem Q_anti : StrictAnti Q := by
  intro x y h
  have hpos : 0 < ∫ u in x..y, phi u :=
    intervalIntegral.integral_pos h phi_cont.continuousOn
      (fun t _ => (phi_pos t).le) ⟨x, ⟨le_rfl, h.le⟩, phi_pos x⟩
  linarith [Q_add x y]

theorem Q_pos (x : ℝ) : 0 < Q x := by
  have h : 0 ≤ Q (x+1) := integral_nonneg fun u => (phi_pos u).le
  exact h.trans_lt (Q_anti (by linarith : x < x+1))

theorem dQ (x : ℝ) : HasDerivAt Q (-phi x) x := by
  have he : Q = fun t => Q 0 - ∫ y in (0:ℝ)..t, phi y := by
    funext t
    linarith [Q_add 0 t]
  rw [he]
  have hd := intervalIntegral.integral_hasDerivAt_right
    (phi_cont.intervalIntegrable 0 x) phi_cont.stronglyMeasurable.stronglyMeasurableAtFilter
    (phi_cont.continuousAt (x:=x))
  simpa using hd.const_sub (Q 0)

theorem phi_limit : Tendsto phi atTop (𝓝 0) := by
  have hpow : Tendsto (fun x : ℝ => x^2) atTop atTop := tendsto_pow_atTop (by decide)
  have he := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp (hpow.atTop_div_const (by norm_num : (0:ℝ)<2)))
  rw [show phi = fun x => (Real.sqrt (2*π))⁻¹ * Real.exp (-x^2/2) from funext phi_eq]
  simpa [Function.comp_def,neg_div]
    using he.const_mul ((Real.sqrt (2*π))⁻¹)

theorem mills (x : ℝ) : x * Q x ≤ phi x := by
  by_cases hx : x ≤ 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hx (Q_pos x).le).trans (phi_pos x).le
  have hd : ∀ t ∈ Ici x, HasDerivAt phi (-(t*phi t)) t := fun t _ => dphi t
  have hn : ∀ t ∈ Ioi x, -(t*phi t) ≤ 0 := by
    intro t ht
    exact neg_nonpos.mpr (mul_nonneg ((not_le.mp hx).le.trans (le_of_lt ht)) (phi_pos t).le)
  have hv := integrableOn_Ioi_deriv_of_nonpos' hd hn phi_limit
  have hi := integral_Ioi_of_hasDerivAt_of_nonpos' hd hn phi_limit
  have ht : IntegrableOn (fun t => t*phi t) (Ioi x) := by simpa using hv.neg
  have hb := setIntegral_mono_on ((int_phi.const_mul x).integrableOn) ht measurableSet_Ioi
    (fun t h => mul_le_mul_of_nonneg_right (le_of_lt h) (phi_pos t).le)
  rw [integral_const_mul] at hb
  rw [integral_neg] at hi
  unfold Q; linarith

theorem H_pos (x : ℝ) : 0 < H x := div_pos (phi_pos x) (Q_pos x)

theorem H_mono : Monotone H := by
  apply monotone_of_hasDerivAt_nonneg
    (f':=fun x => (-(x*phi x)*Q x - phi x*(-phi x)) / Q x ^ 2)
    (fun x => (dphi x).div (dQ x) (Q_pos x).ne')
  intro x
  change 0 ≤ (_:ℝ)/_
  apply div_nonneg _ (sq_nonneg _)
  nlinarith [mul_le_mul_of_nonneg_left (mills x) (phi_pos x).le]

theorem real_tail (μ t : ℝ) : (gaussianReal μ 1).real (Ioi t) = Q (t-μ) := by
  have trans := gaussianReal_map_add_const (μ:=0) (v:=1) μ
  rw [zero_add] at trans
  have h : (fun x : ℝ => x+μ) ⁻¹' Ioi t = Ioi (t-μ) := by
    ext y; simp only [mem_preimage,mem_Ioi]; constructor <;> intro <;> linarith
  rw [Measure.real_def,← trans, Measure.map_apply (by fun_prop) measurableSet_Ioi,h,
    gaussianReal_apply_eq_integral _ one_ne_zero]
  exact ENNReal.toReal_ofReal (integral_nonneg (fun u => (phi_pos u).le))

def score (t x : ℝ) := Real.log (Q (t-x))

theorem score_deriv (t x : ℝ) : HasDerivAt (score t) (H (t-x)) x := by
  have h := ((dQ (t-x)).comp x ((hasDerivAt_id' x).const_sub t)).log (Q_pos (t-x)).ne'
  unfold score
  simpa [Function.comp_def, H] using h

theorem score_increasing (t : ℝ) : StrictMono (score t) :=
  strictMono_of_hasDerivAt_pos (score_deriv t) (fun x => H_pos (t-x))

theorem score_lower {x y : ℝ} (t : ℝ) (xy : x ≤ y) (hy : y ≤ 1) :
    (y-x)*H (t-1) ≤ score t y - score t x := by
  rcases xy.eq_or_lt with rfl | h
  · simp
  obtain ⟨u,hu,der⟩ := exists_hasDerivAt_eq_slope (score t) (fun z => H (t-z)) h
    (fun x _ => (score_deriv t x).continuousAt.continuousWithinAt)
    (fun x _ => score_deriv t x)
  have hb := H_mono (show t-1 ≤ t-u by linarith [hu.2])
  rw [der, le_div_iff₀ (sub_pos.mpr h)] at hb
  rwa [mul_comm]

def clamp (t z : ℝ) := max (score t (-1)) (min z (score t 1))

theorem score_preimage (t z : ℝ) :
    ∃ x ∈ Icc (-1:ℝ) 1, score t x = clamp t z := by
  have ord : (-1:ℝ) ≤ 1 := by norm_num
  apply intermediate_value_Icc ord (f:=score t)
    (fun x _ => (score_deriv t x).continuousAt.continuousWithinAt)
  exact ⟨le_max_left _ _, max_le ((score_increasing t).monotone ord) (min_le_right _ _)⟩

def decode (t z : ℝ) := Classical.choose (score_preimage t z)

theorem decode_spec (t z : ℝ) :
    decode t z ∈ Icc (-1:ℝ) 1 ∧ score t (decode t z) = clamp t z :=
  Classical.choose_spec (score_preimage t z)


/-- The linear Mills lower bound, integrated along the actual secant. -/
theorem score_secant {x y : ℝ} (t : ℝ) (xy : x ≤ y) :
    (y-x)*(t-(x+y)/2) ≤ score t y - score t x := by
  let g (z : ℝ) := score t z - (t*z-z^2/2)
  have hd (z : ℝ) : HasDerivAt g (H (t-z) - (t-z)) z := by
    unfold g
    convert (score_deriv t z).sub (((hasDerivAt_id' z).const_mul t).sub
      (((hasDerivAt_id' z).pow 2).div_const 2)) using 1
    norm_num
  have hm : Monotone g := by
    apply monotone_of_hasDerivAt_nonneg hd
    intro z
    exact sub_nonneg.mpr ((le_div_iff₀ (Q_pos _)).mpr (mills _))
  have hs := hm xy
  unfold g at hs
  linarith

def localSlope (t μ : ℝ) := max (H (t-1)) (t-(μ+1)/2)

theorem localSlope_pos (t μ : ℝ) : 0 < localSlope t μ :=
  (H_pos _).trans_le (le_max_left _ _)

theorem score_local {x y μ : ℝ} (t : ℝ) (xy : x ≤ y) (hy : y ≤ 1) (h : x+y ≤ μ+1) :
    (y-x)*localSlope t μ ≤ score t y - score t x := by
  unfold localSlope
  rcases le_total (H (t-1)) (t-(μ+1)/2) with h' | h'
  · rw [max_eq_right h']
    exact (mul_le_mul_of_nonneg_left (by linarith : t-(μ+1)/2 ≤ t-(x+y)/2)
      (sub_nonneg.mpr xy)).trans (score_secant t xy)
  · rw [max_eq_left h']
    exact score_lower t xy hy

theorem inverse_local (t z μ : ℝ) (hμ : μ ∈ Icc (-1:ℝ) 1) :
    (decode t z - μ)^2 * localSlope t μ^2 ≤ (z - score t μ)^2 := by
  obtain ⟨⟨_,hd⟩,e⟩ := decode_spec t z
  have a := (score_increasing t).monotone hμ.1
  have b := (score_increasing t).monotone hμ.2
  have near : |clamp t z - score t μ| ≤ |z-score t μ| := by
    unfold clamp
    rw [abs_le]
    have := le_abs_self (z-score t μ)
    have := neg_le_abs (z-score t μ)
    simp only [min_def,max_def]
    split_ifs <;> constructor <;> linarith
  have h : |(decode t z-μ)*localSlope t μ| ≤ |z-score t μ| := by
    apply le_trans _ near
    rw [abs_mul,abs_of_pos (localSlope_pos _ _)]
    rcases le_total μ (decode t z) with h|h
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      have hh := score_local (μ:=μ) t h hd (by linarith)
      rw [e] at hh
      exact hh.trans (le_abs_self _)
    · rw [abs_of_nonpos (sub_nonpos.mpr h),neg_sub]
      have hh := score_local (μ:=μ) t h hμ.2 (by linarith)
      rw [e] at hh
      exact hh.trans (by linarith [neg_le_abs (clamp t z - score t μ)])
  rw [← mul_pow]
  exact sq_le_sq.mpr h

theorem inverse_bound (t z μ : ℝ) (hμ : μ ∈ Icc (-1:ℝ) 1) :
    (decode t z - μ)^2 * H (t-1)^2 ≤ (z - score t μ)^2 :=
  (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (H_pos _).le (le_max_left _ _) 2)
    (sq_nonneg _)).trans (inverse_local t z μ hμ)

end
end V8.RealModel
