import Water
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]
theorem avg_water (hn : 0 < n) (p : ι → ℝ) (x : ι → Rows n E)
    (hp : ∀ i, 0 ≤ p i) (sp : ∑ i, p i = 1) (unit : ∀ i, ‖x i‖ = 1) :
    ‖∑ i, p i • x i‖ ≤ 1 ∧ ∑ i, p i*reward (x i) ≤ water hn (∑ i, p i • x i) := by
  have m : ‖∑ i, p i • x i‖ ≤ 1 := by
    apply (norm_sum_le _ _).trans
    refine le_trans (le_of_eq ?_) sp.le
    exact sum_congr rfl fun i _ => by rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (hp i),unit,mul_one]
  refine ⟨m,?_⟩
  rcases water_data hn _ m with ⟨hd,e⟩|⟨s,τ,B,hτ,budget,nuc,fro,dot,fval⟩
  · rw [e,unit_law p x reward hp sp unit _ rfl hd]
  rw [fval]
  exact moment_fill (actions n E) reward (by simp only [Fintype.card_fin]; exact fun _ h => act_radius h)
    act_neg reward_cap reward_attain p x hp sp unit s τ hτ budget B nuc fro dot

omit [FiniteDimensional ℝ E] in
lemma law_proj (p : ι → ℝ) (x : ι → Rows n E) (sp : ∑ i, p i = 1)
    (M Y : Rows n E) (h : ∀ i, ⟪M-x i,Y⟫ = 0) :
    ⟪M-∑ i, p i • x i,Y⟫ = 0 := by
  have eq (i : ι) : ⟪x i,Y⟫ = ⟪M,Y⟫ := by
    have e := h i
    rw [inner_sub_left] at e
    exact (sub_eq_zero.mp e).symm
  simp only [inner_sub_left,sum_inner,real_inner_smul_left,eq,←sum_mul,sp,one_mul,sub_self]
end NNM
