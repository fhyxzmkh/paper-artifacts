import OrderCovariance
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

theorem dot_sym (x y : Vec E) : pairing x y = pairing y x := by
  rw [pair_eq,pair_eq]
  exact sum_congr rfl fun _ _ => mul_comm _ _

theorem dot_pos {x : Vec E} (hne : x ≠ 0) : 0 < pairing x x := by
  obtain ⟨e,he⟩ := Function.ne_iff.mp hne
  rw [pair_eq]
  exact sum_pos' (fun i _ => mul_self_nonneg _) ⟨e,mem_univ _,mul_self_pos.mpr he⟩

def removeAxis (x y : Vec E) : Vec E := y - (pairing x y / pairing x x) • x

theorem axis_split {x : Vec E} (hx : x ≠ 0) (y : Vec E) :
    pairing y y = pairing (removeAxis x y) (removeAxis x y) + (pairing x y)^2 / pairing x x := by
  have h := (dot_pos hx).ne'
  unfold removeAxis
  rw [map_sub,map_smul,dot_sym (y - _ • x) y,dot_sym (y - _ • x) x,map_sub,map_smul,map_sub,map_smul,dot_sym y x]
  simp only [smul_eq_mul]
  field_simp
  ring

variable {Ω : Type} [Fintype Ω]

/-- A finite second moment in each direction of U forces a trace cost.
Peel off one direction without choosing an orthonormal basis. -/
theorem sum_energy (U : Submodule ℝ (Vec E)) (Y : Ω → Vec E) {a : ℝ}
    (hm : ∀ x ∈ U, 3 * ∑ w, (pairing x (Y w))^2 = a * pairing x x) :
    a * finrank ℝ U ≤ 3 * ∑ w, pairing (Y w) (Y w) := by
  generalize hn : finrank ℝ U = n
  induction n generalizing U Y with
  | zero =>
    rw [Nat.cast_zero,mul_zero]
    apply mul_nonneg (by norm_num)
    apply sum_nonneg
    intro w _
    rw [pair_eq]
    exact sum_nonneg fun _ _ => mul_self_nonneg _
  | succ n ih =>
    have hu : 0 < finrank ℝ U := hn.symm ▸ Nat.succ_pos _
    let : Nontrivial U := finrank_pos_iff.mp hu
    obtain ⟨u,hu'⟩ := exists_ne (0 : U)
    let x := u.val
    have hx : x ≠ 0 := fun h => hu' (Subtype.ext h)
    have hp := dot_pos hx
    let f := (pairing x).domRestrict U
    let T := f.ker.map U.subtype
    have hT : finrank ℝ T = n := by
      have hf : Function.Surjective f := by
        intro r
        refine ⟨(r / pairing x x) • u,?_⟩
        rw [map_smul,smul_eq_mul]
        exact div_mul_cancel₀ _ hp.ne'
      have h := f.finrank_range_add_finrank_ker
      rw [LinearMap.range_eq_top.mpr hf,finrank_top,finrank_self,hn] at h
      unfold T
      rw [Submodule.finrank_map_subtype_eq]
      omega
    let Z := fun w => removeAxis x (Y w)
    have hZ (v) (hv : v ∈ T) : 3 * ∑ w, (pairing v (Z w))^2 = a * pairing v v := by
      obtain ⟨z,hz,rfl⟩ := hv
      have he : pairing z.val x = 0 := (dot_sym _ _).trans (LinearMap.mem_ker.mp hz)
      simp only [Z,removeAxis,map_sub,map_smul,smul_eq_mul,he,mul_zero,sub_zero,
        Submodule.subtype_apply]
      exact hm z.val z.property
    have h1 := ih T Z hZ hT
    have h2 := hm x u.property
    rw [sum_congr (s₁ := univ) rfl (fun w _ => axis_split hx (Y w))]
    rw [sum_add_distrib,← sum_div,mul_add,← mul_div_assoc,h2,mul_div_cancel_right₀ _ hp.ne',
      Nat.cast_succ,mul_add,mul_one]
    exact add_le_add_left h1 _

theorem annihilator_size (W L : Submodule ℝ (Vec E)) :
    ∃ U : Submodule ℝ (Vec E), U ≤ W ∧ (∀ x ∈ U, ∀ v ∈ L, pairing x v = 0) ∧
      finrank ℝ W - finrank ℝ L ≤ finrank ℝ U := by
  let T : W →ₗ[ℝ] Module.Dual ℝ L := {
    toFun := fun x => (pairing x.val).domRestrict L
    map_add' := by
      intro a b
      ext u
      simp [pair_eq,add_mul,Finset.sum_add_distrib]
    map_smul' := by
      intro c a
      ext u
      simp [pair_eq,mul_assoc,Finset.mul_sum] }
  refine ⟨T.ker.map W.subtype,?_,?_,?_⟩
  · rintro _ ⟨x,_,rfl⟩
    exact x.property
  · rintro _ ⟨x,hx,rfl⟩ v hv
    exact LinearMap.congr_fun (LinearMap.mem_ker.mp hx) (⟨v,hv⟩ : L)
  · have h := T.range.finrank_le
    rw [Subspace.dual_finrank_eq] at h
    rw [Submodule.finrank_map_subtype_eq]
    have hh := T.finrank_range_add_finrank_ker
    omega

#print axioms sum_energy
#print axioms annihilator_size
end Wd
end Certificate