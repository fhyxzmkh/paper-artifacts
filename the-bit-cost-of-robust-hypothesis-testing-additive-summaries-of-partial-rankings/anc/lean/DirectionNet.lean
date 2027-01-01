import MultiLists
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {J E : Type} [Fintype J] [Fintype E]

def radius (x : Vec J) := Real.sqrt (pairing x x)

theorem rad_nonneg (x : Vec J) : 0 ≤ radius x := Real.sqrt_nonneg _

theorem rad_sq (x : Vec J) : radius x ^ 2 = pairing x x := by
  unfold radius
  apply Real.sq_sqrt
  rw [pair_eq]
  exact sum_nonneg fun _ _ => mul_self_nonneg _

theorem rad_pos {x : Vec J} (hx : x ≠ 0) : 0 < radius x :=
  Real.sqrt_pos_of_pos (dot_pos hx)

theorem rad_cs (x y : Vec J) : |pairing x y| ≤ radius x * radius y := by
  apply le_of_sq_le_sq _ (mul_nonneg (rad_nonneg _) (rad_nonneg _))
  rw [sq_abs,mul_pow,rad_sq,rad_sq,pair_eq,pair_eq,pair_eq]
  simpa only [sq] using sum_mul_sq_le_sq_mul_sq univ x y

theorem rad_unit {x : Vec J} (hx : x ≠ 0) : radius ((radius x)⁻¹ • x) = 1 := by
  have hp := rad_pos hx
  apply le_antisymm
  all_goals
    apply le_of_sq_le_sq _ (by first | exact rad_nonneg _ | norm_num)
    rw [rad_sq,one_pow,map_smul,smul_eq_mul,dot_sym _ x,map_smul,smul_eq_mul,← rad_sq x]
    field_simp
    exact le_rfl

/-- A Euclidean net, with entrywise real vectors. -/
def cover (N : Finset (Vec J)) (η : ℝ) :=
  (∀ v ∈ N, radius v = 1) ∧
  ∀ u : Vec J, radius u = 1 → ∃ v ∈ N, radius (u-v) ≤ η

theorem support_radius {N : Finset (Vec J)} {η b : ℝ} (hn : cover N η)
    (hη : η < 1) (hb : 0 ≤ b) (y : Vec J)
    (h : ∀ v ∈ N, pairing v y ≤ b) : radius y ≤ b / (1-η) := by
  rw [le_div_iff₀ (sub_pos.mpr hη)]
  by_cases hy : y = 0
  · simpa [hy,radius] using hb
  have hp := rad_pos hy
  let u := (radius y)⁻¹ • y
  obtain ⟨v,hv,hd⟩ := hn.2 u (rad_unit hy)
  have hu : pairing u y = radius y := by
    rw [dot_sym]
    unfold u
    rw [map_smul,smul_eq_mul,← rad_sq];field_simp
  have hs := (le_abs_self _).trans ((rad_cs (u-v) y).trans
    (mul_le_mul_of_nonneg_right hd hp.le))
  rw [dot_sym,map_sub,dot_sym y u,hu,dot_sym y v] at hs
  linarith [h v hv]

/-- A different witness at each net point suffices. The upper bound on
the same net controls the norm of each witness in the full space. -/
theorem net_direction {N : Finset (Vec J)} {η a b t : ℝ}
    (hn : cover N η) (hη : η < 1) (he : 0 ≤ η) (hb : 0 ≤ b)
    (gap : t < a - η * (b / (1-η))) (P : Vec E → Prop) (A : J → Vec E)
    (lo : ∀ v ∈ N, ∃ z, P z ∧ a ≤ pairing v (probes A z))
    (hi : ∀ v ∈ N, ∀ z, P z → pairing v (probes A z) ≤ b)
    (r : Vec E) (target : ∀ u : Vec J, radius u = 1 → pairing u (probes A r) ≤ t)
    (x : Vec J) (hx : x ≠ 0) :
    ∃ z, P z ∧ 0 < pairing x (probes A (z-r)) := by
  let u := (radius x)⁻¹ • x
  have hu : radius u = 1 := rad_unit hx
  obtain ⟨v,hv,hd⟩ := hn.2 u hu
  obtain ⟨z,hz,hp⟩ := lo v hv
  have hq := support_radius hn hη hb (probes A z) (fun w hw => hi w hw z hz)
  have hs := (abs_le.mp ((rad_cs (u-v) (probes A z)).trans
    (mul_le_mul hd hq (rad_nonneg _) he))).1
  rw [dot_sym,map_sub,dot_sym _ u,dot_sym _ v] at hs
  have ht : 0 < pairing u (probes A (z-r)) := by
    rw [map_sub,map_sub];linarith [target u hu]
  unfold u at ht
  rw [dot_sym,map_smul,smul_eq_mul,dot_sym] at ht
  exact ⟨z,hz,pos_of_mul_pos_right ht (inv_nonneg.mpr (rad_nonneg _))⟩

#print axioms support_radius
#print axioms net_direction
end Wd
end Certificate