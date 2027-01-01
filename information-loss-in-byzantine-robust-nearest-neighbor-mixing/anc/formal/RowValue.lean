import ActionBall
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

theorem reward_attain (X : Rows n E) : ∃ a ∈ actions n E, ⟪X,a⟫ = reward X := by
  obtain ⟨a,h,e,_⟩ := reward_winner X
  exact ⟨a,h,e⟩

theorem reward_hom (r : ℝ) (hr : 0 < r) (X : Rows n E) :
    reward (r • X) = r * reward X := by
  obtain ⟨a,ha,e⟩ := reward_attain (r • X)
  obtain ⟨b,hb,f⟩ := reward_attain X
  apply le_antisymm
  · rw [←e,real_inner_smul_left]
    exact mul_le_mul_of_nonneg_left (reward_cap _ _ ha) hr.le
  · rw [←f,←real_inner_smul_left]
    exact reward_cap _ _ hb

omit [FiniteDimensional ℝ E] in
theorem unit_act (X : Rows n E) (h : ‖X‖ = 1) : X ∈ actions n E := by
  intro z
  have a := norm_sum_le univ (fun i => z i • X i)
  simp only [norm_smul,Real.norm_eq_abs] at a
  have c := sum_mul_sq_le_sq_mul_sq univ (fun i => |z i|) (fun i => ‖X i‖)
  simp only [sq_abs,← row_norm X,h,one_pow,mul_one] at c
  exact (pow_le_pow_left₀ (norm_nonneg _) a 2).trans c

theorem reward_unit (X : Rows n E) (h : ‖X‖ = 1) :
    1 ≤ reward X ∧ reward X ≤ Real.sqrt n := by
  constructor
  · have e := reward_cap X X (unit_act X h)
    rwa [real_inner_self_eq_norm_sq,h,one_pow] at e
  · obtain ⟨a,ha,e⟩ := reward_attain X
    have b := real_inner_le_norm X a
    rw [e,h,one_mul] at b
    exact b.trans ((Real.le_sqrt (norm_nonneg _) (Nat.cast_nonneg n)).mpr (act_radius ha))

theorem row_tangent (X B : Rows n E) (unit : ‖X‖ = 1) :
    reward X ≤ ⟪B,X⟫ + Real.sqrt ((n:ℝ)+2*reward B+‖B‖^2) := by
  have pb := reward_cap B 0 act_zero
  rw [inner_zero_right] at pb
  have pos : 0 ≤ (n:ℝ) + 2 * reward B + ‖B‖^2 := by positivity
  exact tangent (actions n E) reward (n:ℝ) (fun _ h => act_radius h)
    act_neg reward_cap reward_attain B X _ unit (Real.sqrt_nonneg _) (Real.sq_sqrt pos).ge
end NNM
