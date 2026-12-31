import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
import Mathlib.Analysis.InnerProductSpace.Symmetric

open Set Submodule InnerProductSpace
open scoped RealInnerProductSpace
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel.Ranks

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def lowerSpan (v : ℕ → E) (j : ℕ) : Submodule ℝ E := span ℝ (v '' Iio j)

theorem gramSchmidt_eigen_of_symmetric_triangular (v : ℕ → E) (K : E →ₗ[ℝ] E) (lam : ℕ → ℝ)
    (hK : K.IsSymmetric)
    (hTri : ∀ i, K (v i)-lam i • v i ∈ lowerSpan v i) (j : ℕ) :
    K (gramSchmidt ℝ v j) = lam j • gramSchmidt ℝ v j := by
  let W := lowerSpan v j
  let e := gramSchmidt ℝ v
  have hStable (x : E) (hx : x ∈ W) : K x ∈ W := by
    change x ∈ span ℝ (v '' Iio j) at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      have hVi : v i ∈ W := subset_span (mem_image_of_mem _ hi)
      have hi' : i < j := hi
      have hsub : lowerSpan v i ≤ W :=
        span_mono (image_mono (fun _ h => h.trans_le hi'.le))
      exact (sub_add_cancel (K (v i)) _ ▸ W.add_mem (hsub (hTri i)) (W.smul_mem _ hVi))
    | zero => rw [map_zero]; exact W.zero_mem
    | add x y _ _ hx hy => rw [map_add]; exact W.add_mem hx hy
    | smul a x _ hx => rw [map_smul]; exact W.smul_mem a hx
  have hOrtho (x : E) (hx : x ∈ W) : ⟪e j,x⟫_ℝ = 0 := by
    change x ∈ span ℝ (v '' Iio j) at hx
    rw [← span_gramSchmidt_Iio ℝ v j] at hx
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨i,hi,rfl⟩ := hx
      exact gramSchmidt_orthogonal ℝ v (ne_of_gt (show i < j from hi))
    | zero => exact inner_zero_right _
    | add x y _ _ hx hy => rw [inner_add_right,hx,hy,add_zero]
    | smul a x _ hx => rw [real_inner_smul_right,hx,mul_zero]
  let d := ∑ i ∈ Finset.Iio j, (⟪e i,v j⟫_ℝ / ‖e i‖^2) • e i
  have hd : v j = e j + d := gramSchmidt_def'' ℝ v j
  have hdm : d ∈ W := by
    apply W.sum_mem
    intro i hi
    apply W.smul_mem
    change e i ∈ span ℝ (v '' Iio j)
    rw [← span_gramSchmidt_Iio ℝ v j]
    exact subset_span (mem_image_of_mem _ (Finset.mem_Iio.mp hi))
  let w := K (e j)-lam j • e j
  have hw : w ∈ W := by
    have hJ : K (v j)-lam j • v j ∈ W := hTri j
    have hE : w = (K (v j)-lam j • v j)-(K d-lam j • d) := by
      rw [hd,map_add,smul_add]
      unfold w
      abel
    rw [hE]
    exact W.sub_mem hJ (W.sub_mem (hStable d hdm) (W.smul_mem _ hdm))
  have hW : ⟪w,w⟫_ℝ = 0 := by
    unfold w at *
    rw [inner_sub_left,hK,real_inner_smul_left,hOrtho _ (hStable _ hw),hOrtho _ hw,mul_zero,sub_zero]
  exact sub_eq_zero.mp (inner_self_eq_zero.mp hW)

private theorem orthogonal_sq_norm_sum {ι : Type*} [DecidableEq ι]
    (e : ι → E) (hO : ∀ i j, i ≠ j → ⟪e i,e j⟫_ℝ = 0)
    (s : Finset ι) (c : ι → ℝ) :
    ‖∑ i ∈ s, c i • e i‖^2 = ∑ i ∈ s, (c i)^2*‖e i‖^2 := by
  rw [← real_inner_self_eq_norm_sq,sum_inner]
  apply Finset.sum_congr rfl
  intro i hi
  rw [inner_sum,Finset.sum_eq_single_of_mem i hi]
  · rw [real_inner_smul_left,real_inner_smul_right,real_inner_self_eq_norm_sq]
    ring
  · intro j _ hj
    rw [real_inner_smul_left,real_inner_smul_right,hO _ _ hj.symm,mul_zero,mul_zero]

theorem symmetric_triangular_norm_bound (v : ℕ → E) (K : E →ₗ[ℝ] E) (lam : ℕ → ℝ)
    (hK : K.IsSymmetric)
    (hTri : ∀ i, K (v i)-lam i • v i ∈ lowerSpan v i)
    {ρ : ℝ} (hρ : 0 ≤ ρ) (hEigAbs : ∀ i > 0, |lam i| ≤ ρ)
    {x : E} (hx : x ∈ span ℝ (range v)) (hx0 : ⟪x,v 0⟫_ℝ = 0) :
    ‖K x‖ ≤ ρ*‖x‖ := by
  let e := gramSchmidt ℝ v
  have hO (i j : ℕ) (h : i ≠ j) : ⟪e i,e j⟫_ℝ = 0 := gramSchmidt_orthogonal ℝ v h
  have he0 : e 0 = v 0 := by simpa using (gramSchmidt_bot ℝ v)
  rw [← span_gramSchmidt ℝ v] at hx
  obtain ⟨c,hc⟩ := Finsupp.mem_span_range_iff_exists_finsupp.mp hx
  have hcx : ∑ i ∈ c.support, c i • e i = x := hc
  have h0 : c 0*‖e 0‖^2 = 0 := by
    by_cases h : 0 ∈ c.support
    · rw [← he0,← hcx,sum_inner,Finset.sum_eq_single_of_mem 0 h] at hx0
      · rwa [real_inner_smul_left,real_inner_self_eq_norm_sq] at hx0
      · intro i _ hi
        rw [real_inner_smul_left,hO _ _ hi,mul_zero]
    · rw [Finsupp.notMem_support_iff.mp h,zero_mul]
  have hS := orthogonal_sq_norm_sum e hO c.support (fun i => c i)
  have hKS := orthogonal_sq_norm_sum e hO c.support (fun i => c i*lam i)
  have hE (i : ℕ) : K (e i) = lam i • e i := gramSchmidt_eigen_of_symmetric_triangular v K lam hK hTri i
  have hLeft : ‖K x‖^2 = ∑ i ∈ c.support, (c i*lam i)^2*‖e i‖^2 := by
    conv_lhs => rw [← hcx,map_sum]
    simp_rw [map_smul,hE,smul_smul]
    exact hKS
  have hRight : ‖x‖^2 = ∑ i ∈ c.support, (c i)^2*‖e i‖^2 := by rwa [hcx] at hS
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg hρ (norm_nonneg _))).mp
  rw [mul_pow,hLeft,hRight,Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  by_cases hi : i = 0
  · subst i
    calc
      _ = (c 0*lam 0^2)*(c 0*‖e 0‖^2) := by ring
      _ ≤ _ := by rw [h0,mul_zero]; positivity
  · have hi' : 0 < i := Nat.pos_of_ne_zero hi
    have hn := pow_le_pow_left₀ (abs_nonneg _) (hEigAbs i hi') 2
    rw [sq_abs] at hn
    calc
      _ = (c i)^2*‖e i‖^2*(lam i)^2 := by ring
      _ ≤ (c i)^2*‖e i‖^2*ρ^2 :=
        mul_le_mul_of_nonneg_left hn (mul_nonneg (sq_nonneg _) (sq_nonneg _))
      _ = _ := by ring

end V8.RealModel.Ranks
