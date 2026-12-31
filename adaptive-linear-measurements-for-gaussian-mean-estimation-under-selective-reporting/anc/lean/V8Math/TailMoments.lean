import V8Math.PilotGood
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.MeasureTheory.Integral.Gamma

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {s : ℝ} {k : ℕ}

theorem tail_gamma {s : ℝ} (hs : 0 < s) (hk : 0 < k) :
    (∫ y in Ioi (0:ℝ), 2*Real.exp (-(1/s)*y^((k:ℝ)⁻¹))) = 2*s^k*(k.factorial:ℝ) := by
  have hp : 0 < (k:ℝ) := by positivity
  rw [integral_const_mul,integral_exp_neg_mul_rpow (by positivity) (by positivity),
    show (1:ℝ)/(k:ℝ)⁻¹ = (k:ℝ) by simp,Real.Gamma_nat_eq_factorial,
    show (-1:ℝ)/(k:ℝ)⁻¹ = -(k:ℝ) by simp,Real.rpow_neg (by positivity),
    Real.rpow_natCast,one_div,inv_pow,inv_inv,mul_assoc]

theorem even_tail_moment {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsFiniteMeasure P]
    {f : Ω → ℝ} (hs : 0 < s) (hk : 0 < k)
    (hi : Integrable (fun y => |f y|^(2*k)) P)
    (ht : ∀ x : ℝ, 0 ≤ x → P.real {y | x ≤ |f y|} ≤ 2*Real.exp (-x^2/s)) :
    (∫ y, |f y|^(2*k) ∂P) ≤ 2*s^k*(k.factorial:ℝ) := by
  have hg : IntegrableOn (fun y : ℝ => 2*Real.exp (-(1/s)*y^((k:ℝ)⁻¹))) (Ioi 0) volume := by
    by_contra hn
    have he := tail_gamma hs hk
    rw [integral_undef hn] at he
    have hkp : 0 < (k.factorial:ℝ) := by exact_mod_cast Nat.factorial_pos k
    exact (show 0 < 2*s^k*(k.factorial:ℝ) by positivity).ne he
  rw [hi.integral_eq_integral_meas_le (ae_of_all _ fun _ => pow_nonneg (abs_nonneg _) _),
    ← tail_gamma hs hk]
  apply integral_mono_of_nonneg (ae_of_all _ fun _ => measureReal_nonneg) hg
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ)))] with t ht'
  have h0 : 0 < t := ht'
  have hb : {y | t ≤ |f y|^(2*k)} ⊆ {y | √(t^((k:ℝ)⁻¹)) ≤ |f y|} := by
    intro y hy
    change t ≤ |f y|^(2*k) at hy
    rw [pow_mul] at hy
    have hh := Real.rpow_le_rpow h0.le hy (by positivity : 0 ≤ (k:ℝ)⁻¹)
    rw [Real.pow_rpow_inv_natCast (sq_nonneg _) hk.ne'] at hh
    exact (Real.sqrt_le_iff.mpr ⟨abs_nonneg _,hh⟩)
  have he := (measureReal_mono hb).trans (ht _ (Real.sqrt_nonneg _))
  rw [Real.sq_sqrt (by positivity)] at he
  exact he.trans (le_of_eq (by congr 2;ring))

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem pilot_abs_int (hp : PilotBand n ε) (hh : BandShape h) (a : ℝ) (j : ℕ) :
    Integrable (fun y => |pilotZ n ε y-a|^j) (pilotLaw n ε h) := by
  have he : integrableExpSet (fun y => pilotZ n ε y-a) (pilotLaw n ε h) = univ := by
    apply Set.eq_univ_of_forall
    intro t
    change Integrable (fun y => Real.exp (t*(pilotZ n ε y-a))) (pilotLaw n ε h)
    simp_rw [mul_sub,Real.exp_sub]
    exact (pilotZ_exp_int hp hh t).div_const _
  have h0 : 0 ∈ interior (integrableExpSet (fun y => pilotZ n ε y-a) (pilotLaw n ε h)) := by
    simp [he]
  have hi := (integrable_pow_mul_exp_of_mem_interior_integrableExpSet h0 j).abs
  simpa only [zero_mul,Real.exp_zero,mul_one,abs_pow] using hi

theorem pilot_even_moment (hp : PilotBand n ε) (hh : BandShape h) (hk : 0 < k) :
    (∫ y, |pilotZ n ε y-shapeBias h|^(2*k) ∂pilotLaw n ε h) ≤
      2*(2*pilotVar n ε)^k*(k.factorial:ℝ) := by
  let _ := hh.prob hp.unit
  exact even_tail_moment (f := fun y => pilotZ n ε y-shapeBias h)
    (mul_pos (by norm_num) hp.var_pos) hk (pilot_abs_int hp hh _ _) (fun _ hx => pilotZ_tail hp hh hx)

end
end V8.RealModel
