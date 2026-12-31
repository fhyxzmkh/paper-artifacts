import V8Math.PastMoment

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {B q p M t a : ℝ} {f : ℝ → ℝ}

def gainDrift (M t a u : ℝ) := a*(u-M)/(1-t)
def gainDraw (M t a u z : ℝ) := gainDrift M t a u + √(a-a^2/(1-t))*z

theorem gainDraw_lp (M t a u : ℝ) : MemLp (gainDraw M t a u) 2 standardG :=
  (memLp_const _).add (standardG_memLp.const_mul _)

theorem newMean_lp (M t a u : ℝ) : MemLp (fun z => M+gainDraw M t a u z) 2 standardG :=
  (memLp_const _).add (gainDraw_lp _ _ _ _)

theorem newMean_second (M t a u : ℝ) (hv : 0 ≤ a-a^2/(1-t)) :
    (∫ z, (M+gainDraw M t a u z)^2 ∂standardG) =
      (M+gainDrift M t a u)^2+(a-a^2/(1-t)) := by
  have hi := standardG_memLp.integrable (by norm_num)
  simp only [gainDraw,← add_assoc,add_sq (M+gainDrift M t a u),mul_pow,Real.sq_sqrt hv,← mul_assoc]
  rw [integral_add (f := fun z => (M+gainDrift M t a u)^2+
      2*(M+gainDrift M t a u)*√(a-a^2/(1-t))*z)
      ((integrable_const _).add (hi.const_mul _)) (standardG_memLp.integrable_sq.const_mul _),
    integral_add (integrable_const _) (hi.const_mul _),integral_const_mul,integral_const_mul,
    integral_const,probReal_univ,one_smul,integral_id_gaussianReal,standardG_second]
  ring

theorem Survives.drift_abs (h : Survives B p M t) (ha : 0 ≤ a) (u : ℝ) :
    |gainDrift M t a u| ≤ 2*a*(|u|+1) := by
  have ht : 0 < 1-t := by linarith [h.upper]
  rw [gainDrift,abs_div,abs_mul,abs_of_nonneg ha,abs_of_pos ht,div_le_iff₀ ht]
  have hx : |u-M| ≤ |u|+1 := (abs_sub _ _).trans (by linarith [h.small])
  refine (mul_le_mul_of_nonneg_left hx ha).trans ?_
  nlinarith [mul_le_mul_of_nonneg_left h.upper (show 0 ≤ a*(|u|+1) by positivity)]

theorem drift_aux (hB : 2 ≤ B) (u : ℝ) :
    (|u|+1)/B ≤ rangeWeight B u ∧ (|u|+1)^2/B^2 ≤ 2*rangeWeight B u := by
  have hb : 0 < B := by linarith
  unfold rangeWeight
  constructor
  · field_simp
    nlinarith [sq_nonneg (B-|u|),sq_abs u]
  · field_simp
    nlinarith [sq_nonneg (1-|u|),sq_abs u]

theorem Survives.drift_inc (h : Survives B p M t) (hp : p ≤ q) (hq : 1 ≤ q)
    (ha : 0 ≤ a) (haq : t+a ≤ q/B^2) (u : ℝ) :
    (M+gainDrift M t a u)^2+(a-a^2/(1-t)) ≤
      M^2 + 10*a*q*rangeWeight B u := by
  have hb := h.pos
  have hq0 : 0 < q := by linarith
  have hM := h.limit.trans (div_le_div_of_nonneg_right hp (by positivity))
  have hd := h.drift_abs ha u
  obtain ⟨hl,hr⟩ := drift_aux h.base u
  have hw := rangeWeight_one B u
  have h₁ : 2*M*gainDrift M t a u ≤ a*q*rangeWeight B u := by
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul (mul_le_mul_of_nonneg_left hM (by norm_num)) hd (abs_nonneg _)
      (by positivity)).trans ?_
    calc
      _ = a*q/8*((|u|+1)/B) := by ring
      _ ≤ a*q*rangeWeight B u := by gcongr;linarith [mul_nonneg ha hq0.le]
  have h₂ : gainDrift M t a u^2 ≤ 8*a*q*rangeWeight B u := by
    have hd2 := pow_le_pow_left₀ (abs_nonneg _) hd 2
    rw [sq_abs] at hd2
    have hu : a ≤ q/B^2 := by linarith [h.lower]
    refine hd2.trans ?_
    calc
      _ = 4*a*a*(|u|+1)^2 := by ring
      _ ≤ 4*a*(q/B^2)*(|u|+1)^2 := by gcongr
      _ = 4*a*q*((|u|+1)^2/B^2) := by ring
      _ ≤ 4*a*q*(2*rangeWeight B u) := by gcongr
      _ = _ := by ring
  have h₃ : a ≤ a*q*rangeWeight B u :=
    (le_mul_of_one_le_right ha hq).trans (le_mul_of_one_le_right (by positivity) hw)
  have ht : 0 < 1-t := by linarith [h.upper]
  linarith [div_nonneg (sq_nonneg a) ht.le]

end
end V8.RealModel
