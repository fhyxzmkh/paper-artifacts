import V8Math.PoissonBinomial
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

private theorem exp_symmetric (w : ℝ) (hw : 0 ≤ w) :
    (2*w)^2 ≤ Real.exp (2*w) + Real.exp (-(2*w)) - 2 := by
  have hs := pow_le_pow_left₀ hw (Real.self_le_sinh_iff.mpr hw) 2
  rw [Real.sinh_eq] at hs
  have h : Real.exp w * Real.exp (-w) = 1 := by rw [← Real.exp_add,add_neg_cancel,Real.exp_zero]
  rw [two_mul,neg_add,Real.exp_add,Real.exp_add]
  nlinarith

theorem log_sq_bound {x : ℝ} (hx : 0 < x) :
    (Real.log x)^2 ≤ x + x⁻¹ - 2 := by
  rcases le_total 0 (Real.log x) with h | h
  · have e := exp_symmetric (Real.log x/2) (by linarith)
    rwa [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),Real.exp_neg,Real.exp_log hx] at e
  · have e := exp_symmetric (-Real.log x/2) (by linarith)
    rw [mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),neg_neg,Real.exp_neg,Real.exp_log hx] at e
    linarith

/-- A pointwise majorant so that only two moments of the count need to be integrated. -/
theorem shifted_log (c : ℝ) {x : ℝ} (hx : 0 < x) :
    (Real.log x + c)^2 ≤
      c^2 + (1 + 2*max c 0)*(x-1) + (1 + 2*max (-c) 0)*(x⁻¹-1) := by
  have h := log_sq_bound hx
  rcases le_total 0 c with hc | hc
  · rw [max_eq_left hc,max_eq_right (neg_nonpos.mpr hc)]
    nlinarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx) hc]
  · rw [max_eq_right hc,max_eq_left (neg_nonneg.mpr hc)]
    have he := Real.log_le_sub_one_of_pos (inv_pos.mpr hx)
    rw [Real.log_inv] at he
    nlinarith [mul_le_mul_of_nonneg_left he (neg_nonneg.mpr hc)]

def center (ε : ℝ) := Real.log (1-ε^2) / 2
def radius (ε : ℝ) := Real.log ((1+ε)/(1-ε)) / 2

theorem log_band {ε κ : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2))
    (hk : κ ∈ Icc (1-ε) (1+ε)) :
    (Real.log κ - center ε)^2 ≤ radius ε ^ 2 ∧
    1 + 2*max (Real.log κ - center ε) 0 ≤ 2*κ := by
  obtain ⟨he0,he1⟩ := he
  obtain ⟨hk0,hk1⟩ := hk
  have l : 0 < 1-ε := by linarith
  have r : 0 < 1+ε := by linarith
  have k : 0 < κ := by linarith
  have m : center ε = (Real.log (1-ε) + Real.log (1+ε))/2 := by
    rw [center,show 1-ε^2 = (1-ε)*(1+ε) by ring,Real.log_mul l.ne' r.ne']
  constructor
  · rw [m,radius,Real.log_div r.ne' l.ne']
    apply sq_le_sq.mpr
    apply le_trans _ (le_abs_self _)
    rw [abs_le]
    constructor <;> linarith [Real.log_le_log l hk0,Real.log_le_log k hk1]
  have hm : -(1/2:ℝ) ≤ center ε := by
    have a := Real.log_le_log (by norm_num : (0:ℝ) < 2⁻¹)
      (show (2:ℝ)⁻¹ ≤ 1-ε by linarith)
    rw [Real.log_inv] at a
    have b := Real.log_nonneg (show 1 ≤ 1+ε by linarith)
    rw [m]; linarith [Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ)<2)]
  rcases le_total (Real.log κ - center ε) 0 with h | h
  · rw [max_eq_right h]; linarith
  rw [max_eq_left h]
  linarith [Real.log_le_sub_one_of_pos k]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Y : Fin n → Ω → ℝ}

def normalized (L : ℝ) (k : ℕ) := ((k:ℝ)+1) / L

theorem log_mse (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y P)
    (t c : ℝ) (hL : 0 < rate P Y t) :
    (∫ ω, (Real.log (normalized (rate P Y t) (hits Y t ω)) + c)^2 ∂P) ≤
      c^2 + (1+2*max c 0) / rate P Y t := by
  let L := rate P Y t
  let X (ω : Ω) := normalized L (hits Y t ω)
  let A := 1 + 2*max c 0
  let B := 1 + 2*max (-c) 0
  have hB : 0 ≤ B := by unfold B; positivity
  have ix : Integrable X P := test_integrable P mY t (normalized L)
  have iy : Integrable (fun ω => (X ω)⁻¹) P :=
    test_integrable P mY t (fun k => (normalized L k)⁻¹)
  have mx : (∫ ω, X ω ∂P) = 1 + 1/L := by
    unfold X normalized
    rw [integral_div,integral_add (test_integrable P mY t (fun k => (k:ℝ))) (integrable_const _),
      mean_hits P mY,integral_const,probReal_univ,one_smul,add_div,div_self hL.ne']
  have my : (∫ ω, (X ω)⁻¹ ∂P) ≤ 1 := by
    have e (ω : Ω) : (X ω)⁻¹ = L * (1/((hits Y t ω:ℝ)+1)) := by
      unfold X
      rw [normalized,inv_div,mul_one_div]
    simp_rw [e]
    rw [integral_const_mul]
    exact reciprocal_hits mY ind t
  have i₁ : Integrable (fun ω => A*(X ω-1)) P := (ix.sub (integrable_const 1)).const_mul A
  have i₂ : Integrable (fun ω => B*((X ω)⁻¹-1)) P := (iy.sub (integrable_const 1)).const_mul B
  have il := test_integrable P mY t (fun k => (Real.log (normalized L k) + c)^2)
  calc
    _ ≤ ∫ ω, c^2 + A*(X ω-1) + B*((X ω)⁻¹-1) ∂P := by
      apply integral_mono il (((integrable_const _).add i₁).add i₂)
      intro ω
      apply shifted_log
      exact div_pos (by positivity) hL
    _ ≤ _ := by
      have i₀ : Integrable (fun ω => c^2 + A*(X ω-1)) P := (integrable_const _).add i₁
      rw [integral_add i₀ i₂,
          integral_add (integrable_const _) i₁,integral_const_mul,integral_const_mul,
          integral_sub ix (integrable_const _),integral_sub iy (integrable_const _),mx]
      simp only [integral_const,probReal_univ,one_smul,add_sub_cancel_left,mul_one_div]
      exact add_le_of_nonpos_right (mul_nonpos_of_nonneg_of_nonpos hB (sub_nonpos.mpr my))

end
end V8.RealModel
