import V8Math.CenterRank

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def centerC (m : ℕ) (u τ η : ℝ) := 1-u^2-2*(m*η)-2*u^2*η/τ^2
def centerW (N : ℕ) (u τ : ℝ) := 1/(u*√(N+1/τ^2))
def centerFloor (N m : ℕ) (u τ η : ℝ) :=
  1-2*((m:ℝ)-1)*η+centerC m u τ η*centerW N u τ^2-
    4*(m*η)*centerW N u τ-4*(m*η)^2/centerC m u τ η

variable {I J : Type} [Fintype I] [Fintype J] {B : J → Option I → ℝ}
    {u τ η : ℝ} {m : ℕ}

theorem centerW_eq (N : ℕ) (ht : 0 < τ) (u : ℝ) :
    centerW N u τ = τ/√(1+N*τ^2)/u := by
  have he : (N:ℝ)+1/τ^2 = (1+N*τ^2)/τ^2 := by field_simp;ring
  rw [centerW,he,Real.sqrt_div (by positivity),Real.sqrt_sq ht.le]
  simp only [div_eq_mul_inv,mul_inv,inv_inv]
  ring

theorem centerW_nonneg (N : ℕ) (hu : 0 < u) (τ : ℝ) : 0 ≤ centerW N u τ := by
  unfold centerW;positivity

theorem centerW_le (h : CenterSpace τ B) (ho : OrthoRows B)
    (ht : 0 < τ) (hu : 0 < u) :
    centerW (Fintype.card I) u τ ≤ centerLoad B τ/u := by
  rw [centerW_eq _ ht,centerLoad,← mul_one_div τ]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left (h.sd_lower ho) ht.le) hu.le

theorem center_complete {v w M C : ℝ} (hc : 0 < C) (hw : 0 ≤ w) (hv : w ≤ v) :
    C*w^2-4*M*w-4*M^2/C ≤ C*v^2-4*M*v := by
  rw [sub_le_iff_le_add,← sub_le_iff_le_add',le_div_iff₀ hc]
  linarith only [sq_nonneg (C*(v-w)-2*M),mul_nonneg (sq_nonneg C)
    (mul_nonneg hw (sub_nonneg.mpr hv))]

theorem center_floor_cost (h : CenterSpace τ B) (ho : OrthoRows B)
    (hm : Fintype.card J ≤ m) (ht : 0 < τ) (hu : 0 < u) (hη : 0 ≤ η)
    (hc : 0 < centerC m u τ η) :
    u^2*centerFloor (Fintype.card I) m u τ η ≤
      centerBound u (centerLoad B τ) (sampleTrace B*η) (Fintype.card J*η) := by
  have hp := center_complete (M := m*η) hc (centerW_nonneg _ hu _) (centerW_le h ho ht hu)
  have he : u^2*(1-2*((m:ℝ)-1)*η+
        (centerC m u τ η*(centerLoad B τ/u)^2-4*(m*η)*(centerLoad B τ/u))) =
      u^2*(1-2*((m:ℝ)-1+leftoverSd B none^2)*η)+
        centerLoad B τ^2*(1-u^2-2*(m*η))-4*(m*η)*u*centerLoad B τ := by
    unfold centerC centerLoad
    field_simp
    ring
  apply le_trans _ (center_rank_cost ho (h.available ho) hm ht.le hu hη)
  rw [← he]
  apply mul_le_mul_of_nonneg_left _ (sq_nonneg _)
  unfold centerFloor
  linarith only [hp]

end
end V8.RealModel
