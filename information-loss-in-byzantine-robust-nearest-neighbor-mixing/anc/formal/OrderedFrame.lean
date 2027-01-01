import BaseGram
import House
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I] [DecidableEq I]

theorem ordered_frame (d : I → I → ℝ) (sym : ∀ i j, d i j = d j i)
    (diag : ∀ i, d i i = 0) (nn : ∀ i j, 0 ≤ d i j) :
    ∃ D : I → Sq I, Function.Injective D ∧ (∀ i, (D i)ᵀ * D i = 1) ∧
      ∀ i j l, d i j < d i l → energy (D i-D j) < energy (D i-D l) := by
  obtain ⟨v,h,g⟩ := base_vectors d sym diag nn
  have val (i j : I) (ne : i ≠ j) : 0 < v i ⬝ᵥ v j ∧ v i ⬝ᵥ v j < 1 := by
    have : Nonempty I := ⟨i⟩
    have p : 0 < (Fintype.card I : ℝ) := by exact_mod_cast Fintype.card_pos
    have a := nn i j
    rw [g i j ne]
    exact ⟨by positivity,(div_lt_one (by positivity)).mpr
      ((inv_le_one_of_one_le₀ (show 1 ≤ 1+d i j by linarith)).trans_lt (by linarith))⟩
  refine ⟨fun i => house (v i),?_,fun i => house_gram _ (h i),?_⟩
  · intro i j e
    by_contra ne
    have u := house_dist _ _ (h i) (h j)
    change house (v i) = house (v j) at e
    rw [e,sub_self] at u
    have zero : energy (0 : Sq I) = 0 := by simp [energy]
    nlinarith [(val i j ne).1,(val i j ne).2]
  intro i j l lt
  rw [house_dist _ _ (h i) (h j),house_dist _ _ (h i) (h l)]
  have il : i ≠ l := by rintro rfl; linarith [diag i,nn i j]
  have e : v i ⬝ᵥ v l < v i ⬝ᵥ v j := by
    by_cases ij : i=j
    · rw [←ij,h]; exact (val i l il).2
    rw [g i l il,g i j ij]
    apply div_lt_div_of_pos_right _ (by positivity)
    simpa only [one_div] using one_div_lt_one_div_of_lt (by linarith [nn i j])
      (by linarith : 1+d i j < 1+d i l)
  nlinarith [(val i l il).1]

omit [DecidableEq I] in
theorem uniform_margin [Nonempty I] (D : I → Sq I) :
    ∃ t : ℝ, 0 < t ∧ ∀ i j l, energy (D i-D j) < energy (D i-D l) →
      energy (D i-D j)+8*t^2 ≤ energy (D i-D l) := by
  let f (p : I × I × I) :=
    let a := energy (D p.1 - D p.2.1)
    let b := energy (D p.1 - D p.2.2)
    if a < b then b-a else (1:ℝ)
  obtain ⟨p,_,least⟩ := exists_min_image univ f univ_nonempty
  have pos : 0 < f p := by unfold f; dsimp; split <;> linarith
  refine ⟨Real.sqrt (f p/8),by positivity,?_⟩
  intro i j l h
  have b := least (i,j,l) (mem_univ _)
  have e : f (i,j,l) = energy (D i-D l) - energy (D i-D j) := by simp [f,h]
  rw [e] at b
  rw [Real.sq_sqrt (by positivity)]
  linarith
end NNM
