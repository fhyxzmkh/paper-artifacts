import Basic
import Mathlib.Analysis.Convex.Combination
open Finset
noncomputable section
namespace NNM
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

def normalized (X : Set E) (N : E → ℝ) := (fun x => (N x)⁻¹ • x) '' X

lemma total_pos {ι : Type} [Fintype ι] (p n : ι → ℝ)
    (hp : ∀ i, 0 ≤ p i) (hn : ∀ i, 0 < n i) (s : ∑ i, p i = 1) :
    0 < ∑ i, p i * n i := by
  obtain ⟨i,_,e⟩ := exists_ne_zero_of_sum_ne_zero (s.trans_ne one_ne_zero)
  exact sum_pos' (fun j _ => mul_nonneg (hp j) (hn j).le)
    ⟨i,mem_univ i,mul_pos (lt_of_le_of_ne (hp i) (Ne.symm e)) (hn i)⟩

theorem reweight (X : Set E) (N : E → ℝ) (pos : ∀ x ∈ X, 0 < N x) (d : E) :
    d ∈ convexHull ℝ (normalized X N) ↔
    ∃ (ι : Type) (_ : Fintype ι) (p : ι → ℝ) (x : ι → E),
    (∀ i, 0 ≤ p i) ∧ ∑ i, p i = 1 ∧ (∀ i, x i ∈ X) ∧
    (∑ i, p i*N (x i))⁻¹ • (∑ i, p i • x i) = d := by
  rw [mem_convexHull_iff_exists_fintype]
  constructor
  · rintro ⟨ι,fi,w,y,hw,sw,hy,rfl⟩
    unfold normalized at hy
    choose x hx hxy using hy
    let b i := w i * (N (x i))⁻¹
    let z := ∑ i, b i
    have hz : 0 < z := total_pos w _ hw (fun i => inv_pos.mpr (pos _ (hx i))) sw
    let p i := z⁻¹ * b i
    have mass : ∑ i, p i = 1 := by
      simp only [p,←mul_sum]
      exact inv_mul_cancel₀ hz.ne'
    refine ⟨ι,fi,p,x,fun i => mul_nonneg (inv_nonneg.mpr hz.le)
      (mul_nonneg (hw i) (inv_nonneg.mpr (pos _ (hx i)).le)),mass,hx,?_⟩
    have t : ∑ i, p i * N (x i) = z⁻¹ := by
      calc
        _ = ∑ i, z⁻¹ * w i := by
          apply sum_congr rfl
          intro i _
          simp only [p,b,mul_assoc,inv_mul_cancel₀ (pos _ (hx i)).ne',mul_one]
        _ = _ := by rw [←mul_sum,sw,mul_one]
    rw [t,inv_inv,Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    rw [←hxy i,smul_smul,smul_smul]
    simp only [p,←mul_assoc,mul_inv_cancel₀ hz.ne',one_mul,b]
  · rintro ⟨ι,fi,p,x,hp,sp,hx,rfl⟩
    let z := ∑ i, p i*N (x i)
    have hz : 0 < z := total_pos p _ hp (fun i => pos _ (hx i)) sp
    let w i := z⁻¹ * (p i * N (x i))
    have mass : ∑ i, w i = 1 := by
      simp only [w,←mul_sum]
      exact inv_mul_cancel₀ hz.ne'
    refine ⟨ι,fi,w,fun i => (N (x i))⁻¹ • x i,fun i => mul_nonneg (inv_nonneg.mpr hz.le)
      (mul_nonneg (hp i) (pos _ (hx i)).le),mass,fun i => ⟨x i,hx i,rfl⟩,?_⟩
    rw [Finset.smul_sum]
    apply sum_congr rfl
    intro i _
    simp only [w,smul_smul,mul_assoc,mul_inv_cancel₀ (pos _ (hx i)).ne',mul_one,z]
end NNM
