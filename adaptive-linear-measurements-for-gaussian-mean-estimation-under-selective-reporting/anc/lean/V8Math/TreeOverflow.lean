import V8Math.SearchPilot
import V8Math.TreeBudgetScale
import Mathlib.Probability.Moments.Variance

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel
noncomputable section
namespace Search

theorem rounded_pilot_remainder {n : ℕ} {μ ε t : ℝ} {P : Measure ℝ}
    (z : Ranks.Zone n ε t) (hp : InBand μ ε P) :
    let m := ⌈(n:ℝ)/t^2⌉₊
    (copies P m).real {y | 1/(16*t) < |grandAverage y-(∫ x, x ∂P)|} ≤
      (3538944:ℝ)*radius ε^2/t^7 := by
  have hn : 0 < n := by exact_mod_cast z.np
  apply (rounded_pilot_failure_probability hp ⟨z.sel.1.le,z.sel.2⟩ hn z.tp).trans
  let u := (n:ℝ)/(2304*t^4)
  have ht := z.tp
  have hu : 0 < u := div_pos z.np (by positivity)
  have hExp : exp (-u) ≤ 1/u := by
    rw [exp_neg,← one_div]
    exact one_div_le_one_div_of_le hu (by linarith only [add_one_le_exp u])
  change 2*exp (-(n:ℝ)/(2304*t^4)) ≤ (3538944:ℝ)*radius ε^2/t^7
  have hExp' : exp (-(n:ℝ)/(2304*t^4)) ≤ 1/u := by simpa only [u,neg_div] using hExp
  calc
    _ ≤ 2*(1/u) := mul_le_mul_of_nonneg_left hExp' (by norm_num)
    _ = 4608*t^4/n := by dsimp [u]; field_simp; ring
    _ ≤ 3538944*radius ε^2/t^7 := by
      apply (div_le_div_iff₀ z.np (pow_pos z.tp 7)).mpr
      calc
        4608*t^4*t^7 = 4608*t^11 := by ring
        _ ≤ 4608*(768*n*radius ε^2) := mul_le_mul_of_nonneg_left z.sample_radius_scale (by norm_num)
        _ = 3538944*radius ε^2*n := by ring

/-- Independent bounded block costs have a uniformly small overflow probability. -/
theorem block_budget_overflow {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {B : ℕ} (hB : 0 < B) {b : ℝ}
    {X : Fin B → Ω → ℝ} (mX : ∀ i, AEMeasurable (X i) P) (hInd : iIndepFun X P)
    (hBound : ∀ i, ∀ᵐ ω ∂P, X i ω ∈ Icc (0:ℝ) (2*b))
    (hMean : ∀ i, (∫ ω, X i ω ∂P) ≤ 3) :
    P.real {ω | 6*(B:ℝ) < ∑ i, X i ω} ≤ (4*b^2)/(9*B) := by
  let S := ∑ i, X i
  have hB0 : 0 < (B:ℝ) := by exact_mod_cast hB
  have hLp (i : Fin B) : MemLp (X i) 2 P :=
    memLp_of_bounded (hBound i) (mX i).aestronglyMeasurable _
  have hSlp : MemLp S 2 P := by
    have he : S = fun ω => ∑ i, X i ω := by funext ω; simp only [S,Finset.sum_apply]
    rw [he]
    exact memLp_finsetSum _ fun i _ => hLp i
  have hSm : (∫ ω, S ω ∂P) ≤ 3*(B:ℝ) := by
    simp only [S,Finset.sum_apply]
    rw [integral_finsetSum _ (fun i _ => (hLp i).integrable (by norm_num))]
    calc
      _ ≤ ∑ _i : Fin B, (3:ℝ) := Finset.sum_le_sum fun i _ => hMean i
      _ = _ := by simp [mul_comm]
  have hSub : {ω | 6*(B:ℝ) < ∑ i, X i ω} ⊆ {ω | 3*(B:ℝ) ≤ |S ω-(∫ z, S z ∂P)|} := by
    intro ω hω
    change 6*(B:ℝ) < ∑ i, X i ω at hω
    have he : S ω = ∑ i, X i ω := Finset.sum_apply _ _ _
    change 3*(B:ℝ) ≤ _
    exact (show 3*(B:ℝ) ≤ S ω-(∫ z, S z ∂P) by linarith only [he,hω,hSm]).trans (le_abs_self _)
  have hVar (i : Fin B) : variance (X i) P ≤ 4*b^2 := by
    apply (variance_le_expectation_sq (hLp i).aestronglyMeasurable).trans
    have hx : (∫ ω, (X i ω)^2 ∂P) ≤ ∫ _ω : Ω, (2*b)^2 ∂P :=
      integral_mono_ae (hLp i).integrable_sq (integrable_const _) ((hBound i).mono fun ω hw =>
        pow_le_pow_left₀ hw.1 hw.2 2)
    simpa [pow_two,mul_assoc,mul_left_comm,mul_comm,show (2:ℝ)*2=4 by norm_num] using hx
  have hVarS : variance S P ≤ (B:ℝ)*(4*b^2) := by
    dsimp only [S]
    rw [IndepFun.variance_sum (fun i _ => hLp i) (fun _ _ _ _ hij => hInd.indepFun hij)]
    calc
      _ ≤ ∑ _i : Fin B, 4*b^2 := Finset.sum_le_sum fun i _ => hVar i
      _ = _ := by simp
  have hCh := meas_ge_le_variance_div_sq hSlp (show 0 < 3*(B:ℝ) by positivity)
  have hCh' := ENNReal.toReal_mono ENNReal.ofReal_ne_top hCh
  rw [ENNReal.toReal_ofReal (div_nonneg (variance_nonneg _ _) (sq_nonneg _))] at hCh'
  exact (measureReal_mono hSub).trans (hCh'.trans
    (calc
      _ ≤ ((B:ℝ)*(4*b^2))/(3*(B:ℝ))^2 := div_le_div_of_nonneg_right hVarS (sq_nonneg _)
      _ = _ := by field_simp [hB0.ne']; ring))

end Search
end
end V8.RealModel

