import V8Math.TreeRiskCompare
import V8Math.OrderRiskArithmetic

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem correction_allowances {C ξ : ℝ} (hξ : 0 < ξ) :
    ∃ β ρ : ℝ, 0 < β ∧ 0 < ρ ∧ 4*β+4*√C*ρ+2*ρ^2 ≤ ξ := by
  let β := ξ/12
  let ρ := min 1 (ξ/(12*(1+√C)))
  have hρ : 0 < ρ := lt_min (by norm_num) (by positivity)
  have hρ1 : ρ ≤ 1 := min_le_left _ _
  have hρξ : ρ*(12*(1+√C)) ≤ ξ := (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  have hsq := mul_le_mul_of_nonneg_left hρ1 hρ.le
  refine ⟨β,ρ,by positivity, hρ,?_⟩
  dsimp only [β]
  nlinarith only [hρξ,hsq,mul_nonneg hρ.le (sqrt_nonneg C)]

theorem zone_correction_risk {n : ℕ} {ε t : ℝ} (z : Ranks.Zone n ε t)
    {X D : Ω → ℝ} (hX : MemLp X 2 P) (hD : MemLp D 2 P) {C β ρ : ℝ}
    (hC : 0 ≤ C) (hβ : 0 ≤ β) (hρ : 0 ≤ ρ)
    (hMean : |∫ ω, X ω ∂P| ≤ radius ε/t)
    (hVar : variance X P ≤ C/((ranks t ε:ℝ)*t^2))
    (hBias : |∫ ω, D ω ∂P| ≤ β/((ranks t ε:ℝ)*t))
    (hNoise : √(∫ ω, D ω^2 ∂P) ≤ ρ/(√(ranks t ε:ℝ)*t)) :
    (∫ ω, (X ω+D ω)^2 ∂P) ≤
      (∫ ω, X ω^2 ∂P)+(4*β+4*√C*ρ+2*ρ^2)*(radius ε^2/t^4) := by
  let k : ℝ := ranks t ε
  let A := radius ε
  have hk : 0 < k := z.cut.kp
  have ht := z.tp
  have hA := z.ap
  have hA1 : A ≤ 1 := by linarith only [z.au]
  have hS : 0 < √k := sqrt_pos.mpr hk
  have hzeta := z.inv_rank_variance
  have ha : 0 ≤ A^2/t^4 := by positivity
  have hVar' : √(variance X P) ≤ √C/(√k*t) := by
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (variance_nonneg _ _),div_pow,mul_pow,sq_sqrt hC,sq_sqrt hk.le]
    exact hVar
  have hD₂ : (∫ ω, D ω^2 ∂P) ≤ ρ^2/(k*t^2) := by
    have hh := pow_le_pow_left₀ (sqrt_nonneg _) hNoise 2
    rw [sq_sqrt (integral_nonneg (fun _ => sq_nonneg _)),div_pow,mul_pow,sq_sqrt hk.le] at hh
    exact hh
  have hBiasTerm : 2*|∫ ω, X ω ∂P| * |∫ ω, D ω ∂P| ≤ 4*β*(A^2/t^4) := by
    calc
      _ ≤ 2*(A/t)*(β/(k*t)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hMean (by norm_num)) hBias (abs_nonneg _) (by positivity)
      _ = (2*A*β)*(1/(k*t^2)) := by field_simp
      _ ≤ (2*A*β)*(2*(A^2/t^4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hzeta.trans_eq (by ring)
      _ ≤ _ := by nlinarith only [mul_le_mul_of_nonneg_right hA1 (mul_nonneg hβ ha)]
  have hNoiseTerm : 2*√(variance X P)*√(∫ ω, D ω^2 ∂P) ≤ 4*√C*ρ*(A^2/t^4) := by
    calc
      _ ≤ 2*(√C/(√k*t))*(ρ/(√k*t)) := mul_le_mul
        (mul_le_mul_of_nonneg_left hVar' (by norm_num)) hNoise (sqrt_nonneg _) (by positivity)
      _ = (2*√C*ρ)*(1/(k*t^2)) := by
        rw [mul_assoc,div_mul_div_comm,show √k*t*(√k*t)=k*t^2 by
          rw [← sq,mul_pow,sq_sqrt hk.le]]
        ring
      _ ≤ (2*√C*ρ)*(2*(A^2/t^4)) := by
        apply mul_le_mul_of_nonneg_left _ (by positivity)
        exact hzeta.trans_eq (by ring)
      _ = _ := by ring
  have hCorrection : (∫ ω, D ω^2 ∂P) ≤ 2*ρ^2*(A^2/t^4) := by
    calc
      _ ≤ ρ^2/(k*t^2) := hD₂
      _ = ρ^2*(1/(k*t^2)) := by ring
      _ ≤ ρ^2*(2*(A^2/t^4)) := mul_le_mul_of_nonneg_left (hzeta.trans_eq (by ring)) (sq_nonneg ρ)
      _ = _ := by ring
  have h := add_correction_risk_le hX hD
  linarith only [h,hBiasTerm,hNoiseTerm,hCorrection]

end Search
end
end V8.RealModel

