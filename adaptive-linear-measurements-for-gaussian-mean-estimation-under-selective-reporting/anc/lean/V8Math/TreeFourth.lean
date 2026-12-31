import V8Math.TreeOverflow
import Mathlib.Probability.Independence.Integration

open Real MeasureTheory ProbabilityTheory Set
open scoped Real ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

private theorem integrable_bounded_monomial {X Y : Ω → ℝ} {a b : ℝ}
    (hX : Measurable X) (hY : Measurable Y)
    (ha : ∀ ω, |X ω| ≤ a) (hb : ∀ ω, |Y ω| ≤ b) (j k : ℕ) :
    Integrable (fun ω => (X ω)^j*(Y ω)^k) P := by
  apply Integrable.of_bound (((hX.pow_const j).mul (hY.pow_const k)).aestronglyMeasurable) (a^j*b^k)
  exact ae_of_all P (fun ω => by
    rw [Real.norm_eq_abs,Pi.mul_apply,abs_mul,abs_pow,abs_pow]
    exact mul_le_mul (pow_le_pow_left₀ (abs_nonneg _) (ha ω) _)
      (pow_le_pow_left₀ (abs_nonneg _) (hb ω) _) (pow_nonneg (abs_nonneg _) _)
      ((pow_nonneg (abs_nonneg (X ω)) j).trans (pow_le_pow_left₀ (abs_nonneg _) (ha ω) _)))

theorem fourth_add_centered {X Y : Ω → ℝ} {a b : ℝ} (mX : Measurable X) (mY : Measurable Y)
    (ha : ∀ ω, |X ω| ≤ a) (hb : ∀ ω, |Y ω| ≤ b) (hInd : X ⟂ᵢ[P] Y)
    (hX0 : (∫ ω, X ω ∂P) = 0) (hY0 : (∫ ω, Y ω ∂P) = 0) :
    (∫ ω, (X ω+Y ω)^4 ∂P) =
      (∫ ω, (X ω)^4 ∂P)+6*(∫ ω, (X ω)^2 ∂P)*(∫ ω, (Y ω)^2 ∂P)+(∫ ω, (Y ω)^4 ∂P) := by
  have hf (j k : ℕ) :
      (∫ ω, X ω^j*Y ω^k ∂P) = (∫ ω, X ω^j ∂P)*(∫ ω, Y ω^k ∂P) := by
    have ind := hInd.comp (show Measurable (fun r : ℝ => r^j) from measurable_id'.pow_const j)
      (show Measurable (fun r : ℝ => r^k) from measurable_id'.pow_const k)
    exact ind.integral_fun_mul_eq_mul_integral (mX.pow_const j).aestronglyMeasurable
      (mY.pow_const k).aestronglyMeasurable
  have hI (j k : ℕ) := integrable_bounded_monomial (P:=P) mX mY ha hb j k
  have hI₄ : Integrable (fun ω => X ω^4) P := by simpa only [pow_zero,mul_one] using hI 4 0
  have hJ₄ : Integrable (fun ω => Y ω^4) P := by simpa only [pow_zero,one_mul] using hI 0 4
  have he (ω : Ω) : (X ω+Y ω)^4 =
      X ω^4+(4*(X ω^3*Y ω^1)+(6*(X ω^2*Y ω^2)+(4*(X ω^1*Y ω^3)+Y ω^4))) := by ring
  simp_rw [he]
  have hTail₂ : Integrable (fun ω => 4*(X ω^1*Y ω^3)+Y ω^4) P := (hI 1 3).const_mul 4 |>.add hJ₄
  have hTail₃ : Integrable (fun ω => 6*(X ω^2*Y ω^2)+(4*(X ω^1*Y ω^3)+Y ω^4)) P :=
    ((hI 2 2).const_mul 6).add hTail₂
  have hTail₄ : Integrable (fun ω => 4*(X ω^3*Y ω^1)+(6*(X ω^2*Y ω^2)+(4*(X ω^1*Y ω^3)+Y ω^4))) P :=
    ((hI 3 1).const_mul 4).add hTail₃
  rw [integral_add hI₄ hTail₄]
  have h₃ : Integrable (fun ω => 4*(X ω^3*Y ω^1)) P := (hI 3 1).const_mul 4
  have h₂ : Integrable (fun ω => 6*(X ω^2*Y ω^2)) P := (hI 2 2).const_mul 6
  have h₁ : Integrable (fun ω => 4*(X ω^1*Y ω^3)) P := (hI 1 3).const_mul 4
  rw [integral_add h₃ hTail₃,integral_add h₂ hTail₂,integral_add h₁ hJ₄]
  have hCrossX : (∫ ω, X ω^3*Y ω ∂P) = 0 := by simpa only [pow_one,hY0,mul_zero] using hf 3 1
  have hCrossY : (∫ ω, X ω*Y ω^3 ∂P) = 0 := by simpa only [pow_one,hX0,zero_mul] using hf 1 3
  simp only [integral_const_mul,pow_one,hCrossX,hCrossY,hf 2 2,mul_zero,zero_add]
  ring

theorem bounded_centered_second {ι : Type} (s : Finset ι) {X : ι → Ω → ℝ}
    {R : ℝ} (mX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hb : ∀ i ω, |X i ω| ≤ R) (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0) :
    (∫ ω, (∑ i ∈ s, X i ω)^2 ∂P) = ∑ i ∈ s, ∫ ω, X i ω^2 ∂P := by
  have hi (i : ι) : MemLp (X i) 2 P := by
    refine memLp_of_bounded (ae_of_all P (fun ω => abs_le.mp (hb i ω))) (mX i).aestronglyMeasurable 2
  let S := fun ω => ∑ i ∈ s, X i ω
  have hSm : (∫ ω, S ω ∂P) = 0 := by
    dsimp only [S]
    rw [integral_finsetSum _ (fun i _ => (hi i).integrable (by norm_num))]
    exact Finset.sum_eq_zero (fun i _ => h0 i)
  have hs : variance S P = ∑ i ∈ s, variance (X i) P := by
    have hS : S = ∑ i ∈ s, X i := by funext ω; simp only [S,Finset.sum_apply]
    rw [hS]
    exact IndepFun.variance_sum (fun i _ => hi i) (fun _ _ _ _ hij => hInd.indepFun hij)
  rw [variance_eq_integral (Finset.measurable_fun_sum _ (fun i _ => mX i)).aemeasurable,hSm] at hs
  simp only [sub_zero] at hs
  refine hs.trans (Finset.sum_congr rfl (fun i _ => ?_))
  rw [variance_eq_integral (mX i).aemeasurable,h0 i]
  simp only [sub_zero]

theorem fourth_sum_centered_le {ι : Type} (s : Finset ι) {X : ι → Ω → ℝ} {R : ℝ}
    (mX : ∀ i, Measurable (X i)) (hInd : iIndepFun X P)
    (hb : ∀ i ω, |X i ω| ≤ R) (h0 : ∀ i, (∫ ω, X i ω ∂P) = 0) :
    (∫ ω, (∑ i ∈ s, X i ω)^4 ∂P) ≤
      (∑ i ∈ s, ∫ ω, X i ω^4 ∂P)+3*(∑ i ∈ s, ∫ ω, X i ω^2 ∂P)^2 := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hni ih =>
    simp only [Finset.sum_insert hni]
    let S := fun ω => ∑ j ∈ s, X j ω
    have mS : Measurable S := Finset.measurable_fun_sum _ (fun j _ => mX j)
    have hSb (ω : Ω) : |S ω| ≤ (s.card:ℝ)*R := by
      exact (Finset.abs_sum_le_sum_abs _ _).trans
        ((Finset.sum_le_sum (fun j _ => hb j ω)).trans_eq (by simp))
    have hS0 : (∫ ω, S ω ∂P) = 0 := by
      dsimp only [S]
      have hXi (j : ι) : Integrable (X j) P :=
        Integrable.of_bound (mX j).aestronglyMeasurable R
          (ae_of_all _ (fun ω => by simpa [Real.norm_eq_abs] using hb j ω))
      rw [integral_finsetSum _ (fun j _ => hXi j)]
      exact Finset.sum_eq_zero (fun j _ => h0 j)
    have hIS : X i ⟂ᵢ[P] S := by
      have he : S = ∑ j ∈ s, X j := by funext ω; simp only [S,Finset.sum_apply]
      rw [he]
      exact (hInd.indepFun_finsetSum_of_notMem mX hni).symm
    change (∫ ω, (X i ω+S ω)^4 ∂P) ≤ _
    rw [fourth_add_centered (mX i) mS (hb i) hSb hIS (h0 i) hS0]
    have hSecond : (∫ ω, S ω^2 ∂P) = ∑ j ∈ s, ∫ ω, X j ω^2 ∂P :=
      bounded_centered_second s mX hInd hb h0
    rw [hSecond]
    dsimp only [S]
    nlinarith only [ih,sq_nonneg (∫ ω, X i ω^2 ∂P)]

end Search
end
end V8.RealModel

