import V8Math.CenterPrediction

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {P Q : Measure ℝ} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {τ u η : ℝ} {B : J → Option I → ℝ} {ψ : (J → ℝ) → ℝ}

def centerBound (u w v M : ℝ) :=
  u^2+w^2*(1-u^2)-2*(u+w)*(u*v+w*M)

theorem center_observed_bound (ho : OrthoRows B) (hv : leverage B none < 1)
    (ht : 0 ≤ τ) (hu : 0 < u) (hη : 0 ≤ η) (hp : CenterAlt P u η) (hq : CenterAlt Q u η)
    (mψ : Measurable ψ) (bψ : ∀ z, ψ z ∈ Icc (-1:ℝ) 1) :
    centerBound u (centerLoad B τ) (sampleTrace B*η) (Fintype.card J*η) ≤
      (centerRisk B τ u ψ P+centerRisk B τ (-u) ψ Q)/2 := by
  have hl := center_single_lower ho hv ht hu hη hp mψ bψ (s := 1) (by norm_num)
  have hr := center_single_lower ho hv ht hu hη hq mψ bψ (s := -1) (by norm_num)
  rw [one_mul] at hl
  rw [neg_one_mul] at hr
  have hs := center_sign_bound ho hη hp hq (centerPredict_meas B τ u mψ)
    (centerPredict_lp hp B τ mψ bψ) (centerPredict_lp hq B τ mψ bψ)
  have hw := centerLoad_nonneg B ht
  unfold centerBound
  linarith only [hl,hr,mul_le_mul_of_nonneg_left hs (show 0 ≤ (u+centerLoad B τ)*u by positivity)]

theorem center_price {w v M L : ℝ} (hu : 0 ≤ u) (hw : 0 ≤ w) (hv : v ≤ M)
    (hm : M ≤ L) :
    u^2*(1-2*v)+w^2*(1-u^2-2*L)-4*L*u*w ≤ centerBound u w v M := by
  unfold centerBound
  linarith only [mul_le_mul_of_nonneg_right (hv.trans hm) (show 0 ≤ u*w by positivity),
    mul_le_mul_of_nonneg_right hm (show 0 ≤ w*(u+w) by positivity)]

theorem center_rank_cost {m : ℕ} (ho : OrthoRows B) (hv : leverage B none < 1)
    (hm : Fintype.card J ≤ m) (ht : 0 ≤ τ) (hu : 0 < u) (hη : 0 ≤ η) :
    u^2*(1-2*((m:ℝ)-1+leftoverSd B none^2)*η)+
      centerLoad B τ^2*(1-u^2-2*(m*η))-4*(m*η)*u*centerLoad B τ ≤
    centerBound u (centerLoad B τ) (sampleTrace B*η) (Fintype.card J*η) := by
  have hd : (Fintype.card J:ℝ) ≤ m := by exact_mod_cast hm
  have hn : 0 ≤ leverage B none := Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hs := center_price hu.le (centerLoad_nonneg B ht)
    (mul_le_mul_of_nonneg_right (sub_le_self (Fintype.card J:ℝ) hn) hη)
    (mul_le_mul_of_nonneg_right hd hη)
  rw [center_sd_square hv,center_observed_trace ho]
  linarith only [hs,mul_le_mul_of_nonneg_right hd (mul_nonneg (sq_nonneg u) hη)]

end
end V8.RealModel
