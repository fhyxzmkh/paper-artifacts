import Mathlib.Analysis.InnerProductSpace.Projection.Minimal
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Module

open Real InnerProductSpace
namespace Polar
noncomputable section
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- First projection in Section 3.2. The hypotheses expose which difference
lies in the measured space and the dual-norm bound for that difference. -/
theorem clipped_projection {K : Set H} (Y U G Δ : H)
    (hK : Convex ℝ K) (hu : U ∈ K) (hg : G ∈ K)
    (proj : ‖Y-U‖ = ⨅ w : K, ‖Y-(w : H)‖)
    (inRange : ⟪Y-G, U-G⟫_ℝ = ⟪Δ,U-G⟫_ℝ)
    {L : ℝ} (dual : ⟪Δ,U-G⟫_ℝ ≤ L) : ‖U-G‖^2 ≤ L := by
  have h := (norm_eq_iInf_iff_real_inner_le_zero hK hu).mp proj G hg
  rw [show G-U = -(U-G) by abel, inner_neg_right] at h
  rw [show Y-G = Y-U + (U-G) by abel, inner_add_left,
    real_inner_self_eq_norm_sq] at inRange
  linarith only [h,inRange,dual]

def Optimal (K : Set H) (y : H) (a : ℝ) (w : H) : Prop :=
  w ∈ K ∧ ∀ v ∈ K, ⟪y,v⟫_ℝ-a/2*‖v‖^2 ≤ ⟪y,w⟫_ℝ-a/2*‖w‖^2

theorem optimality {K : Set H} {y w : H} {a : ℝ} (ha : 0 < a)
    (hK : Convex ℝ K) (hw : Optimal K y a w) :
    ∀ v ∈ K, ⟪y-a • w,v-w⟫_ℝ ≤ 0 := by
  let u := a⁻¹ • y
  have hu : a • u = y := smul_inv_smul₀ ha.ne' y
  have h : ‖u-w‖ = ⨅ v : K, ‖u-(v : H)‖ := by
    have : Nonempty K := ⟨⟨w,hw.1⟩⟩
    apply le_antisymm
    · apply le_ciInf
      intro v
      have ht := hw.2 v v.property
      rw [← hu,real_inner_smul_left u (v : H) a,real_inner_smul_left u w a] at ht
      have hs : ‖u-w‖^2 ≤ ‖u-(v : H)‖^2 := by
        apply le_of_mul_le_mul_left _ ha
        rw [norm_sub_sq_real,norm_sub_sq_real]
        linarith only [ht]
      nlinarith only [hs,norm_nonneg (u-w),norm_nonneg (u-(v : H))]
    · exact ciInf_le (f:=fun v : K => ‖u-(v : H)‖)
        ⟨0,by rintro _ ⟨v,rfl⟩; exact norm_nonneg _⟩ ⟨w,hw.1⟩
  intro v hv
  have hh := (norm_eq_iInf_iff_real_inner_le_zero hK hw.1).mp h v hv
  rw [← hu, ← smul_sub, real_inner_smul_left]
  exact mul_nonpos_of_nonneg_of_nonpos ha.le hh

theorem decoder_stability {K : Set H} {y x w v : H} {a b : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hK : Convex ℝ K)
    (hw : Optimal K y a w) (hv : Optimal K x b v) :
    b * ‖w-v‖ ≤ ‖y-x‖ + |a-b| * ‖w‖ := by
  have p := optimality ha hK hw v hv.1
  have q := optimality hb hK hv w hw.1
  rw [show v-w = -(w-v) by abel, inner_neg_right] at p
  have h : 0 ≤ ⟪(y-a • w)-(x-b • v),w-v⟫_ℝ := by
    rw [inner_sub_left]
    linarith
  rw [show (y-a • w)-(x-b • v) = (y-x) - (a-b) • w - b • (w-v) by module,
    inner_sub_left,real_inner_smul_left,real_inner_self_eq_norm_sq] at h
  have hn : ‖(y-x) - (a-b) • w‖ ≤ ‖y-x‖ + |a-b| * ‖w‖ := by
    simpa [norm_smul] using norm_sub_le (y-x) ((a-b) • w)
  by_cases hz : ‖w-v‖ = 0
  · rw [hz, mul_zero]; positivity
  apply le_of_mul_le_mul_right _ (lt_of_le_of_ne (norm_nonneg _) (Ne.symm hz))
  have hc := (le_abs_self _).trans (abs_real_inner_le_norm ((y-x) - (a-b) • w) (w-v))
  linarith only [h,hc,mul_le_mul_of_nonneg_right hn (norm_nonneg (w-v))]

theorem penalty_cost {K : Set H} {y w : H} {a p : ℝ} (v : H)
    (hw : Optimal K y a w) (hv : v ∈ K) (ha : 0 ≤ a) (bound : ‖v‖^2 ≤ p) :
    ⟪y,v⟫_ℝ - a*p/2 ≤ ⟪y,w⟫_ℝ := by
  linarith only [hw.2 v hv, mul_le_mul_of_nonneg_left bound ha,
    mul_nonneg ha (sq_nonneg ‖w‖)]

theorem scale_feasible {u θ ε qG qY : ℝ} (hu : 0 < u) (ht : u/2 ≤ θ)
    (small : ε ≤ u/200) (dual : θ/20 ≤ qG) (perturb : |qG - qY| ≤ 2*ε) :
    θ/40 ≤ qY ∧ 10 ≤ (400/θ) * qY := by
  have hy : θ/40 ≤ qY := by linarith only [hu, ht,small,dual,(abs_le.mp perturb).2]
  refine ⟨hy, ?_⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ (by linarith : 0 < θ)]
  linarith only [hy]

theorem balanced_penalty {ε : ℝ} (h : 0 < ε) :
    √ε / √(√ε) + √(√ε) = 2 * √(√ε) := by
  have hpos : 0 < √(√ε) := by positivity
  field_simp
  nlinarith only [sq_sqrt (sqrt_nonneg ε)]

end
end Polar

#print axioms Polar.clipped_projection
#print axioms Polar.optimality
#print axioms Polar.decoder_stability
#print axioms Polar.penalty_cost
#print axioms Polar.scale_feasible
#print axioms Polar.balanced_penalty
