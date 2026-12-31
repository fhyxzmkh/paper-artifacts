import V8Math.FixedBridge

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge

def spreadSite (u : ℝ) := u-1/u
def spreadFactor (u : ℝ) := (spreadSite u/u)^6/(1+64/(spreadSite u)^2)
def spreadConstant : ℝ := 1/32768

theorem spreadConstant_pos : 0 < spreadConstant := by norm_num [spreadConstant]

variable {ε u t : ℝ}

theorem spread_site_large (hu : 129 ≤ u) : 128 ≤ spreadSite u ∧ u/2 ≤ spreadSite u := by
  have h : 1/u ≤ 1 := (div_le_one (by linarith)).mpr (by linarith)
  unfold spreadSite
  constructor <;> linarith

theorem spread_price_scale (hu : 129 ≤ u) :
    spreadConstant*u^2 ≤ (4096/(spreadSite u)^2)⁻¹-1 := by
  obtain ⟨ht,h⟩ := spread_site_large hu
  have he := pow_le_pow_left₀ (by linarith : 0 ≤ u/2) h 2
  rw [inv_div,spreadConstant]
  nlinarith only [he,pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 128) ht 2]

theorem star_lead (he : ε ∈ Ioc (0:ℝ) (1/2)) (u t : ℝ) :
    starBudget ε u*leading ε t = 2*u^3/t^5*exp ((u^2-t^2)/2-1) := by
  have hc := base_positive he
  have hr := (radius_bounds he.1 he.2).1
  have hp : 0 < √(2*π) := by positivity
  rw [starBudget,leading,phi_eq,show (u^2-t^2)/2-1 = (u^2/2+(-t^2/2))-1 by ring,
    exp_sub,exp_add]
  by_cases h : t = 0
  · simp [h]
  field_simp
  ring

theorem star_lead_le (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u) :
    starBudget ε u*leading ε (spreadSite u) ≤ 2*u^3/(spreadSite u)^5 := by
  have hp : 0 < u := by linarith
  have ht : 0 < spreadSite u := by linarith [(spread_site_large hu).1]
  rw [star_lead he]
  apply mul_le_of_le_one_right (by positivity)
  apply exp_le_one_iff.mpr
  rw [show (u^2-(spreadSite u)^2)/2-1 = -1/(2*u^2) by unfold spreadSite;field_simp;ring]
  exact div_nonpos_of_nonpos_of_nonneg (by norm_num) (by positivity)

theorem star_deficit (he : ε ∈ Ioc (0:ℝ) (1/2)) (hu : 129 ≤ u) :
    spreadFactor u*starBudget ε u*ceiling ε (spreadSite u) ≤ 1-(spreadSite u/u)^2 := by
  have hp : 0 < u := by linarith
  have ht : 0 < spreadSite u := by linarith [(spread_site_large hu).1]
  rw [spreadFactor,ceiling,show ∀ a b c d : ℝ, 0 < b → a/b*c*(d*b) = a*(c*d) from
    fun a b c d hb => by field_simp]
  apply (mul_le_mul_of_nonneg_left (star_lead_le he hu)
    (by positivity : 0 ≤ (spreadSite u/u)^6)).trans
  rw [show (spreadSite u/u)^6*(2*u^3/(spreadSite u)^5) =
    1-(spreadSite u/u)^2-1/u^4 by
    rw [show (spreadSite u/u)^6*(2*u^3/(spreadSite u)^5) = 2*spreadSite u/u^3 by field_simp]
    unfold spreadSite
    field_simp
    ring]
  exact sub_le_self _ (by positivity)
  positivity

end
end V8.RealModel
