import SparseSupport

set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace Preprint.Triple
open Paper Spectral
variable {m : ℕ} (q : MaskLaw (m*3))

theorem first (j : Fin 3) : ∑ y, prob y * sign (y j) = 0 := by
  have h : ∀ l : Fin 3, (∑ y, allowed y * s y l) = 0 := by decide +kernel
  have e (y : X) : sign (y j) = (s y j : ℝ) := by simp [s,sign]
  simp only [prob,e,div_mul_eq_mul_div,← Int.cast_mul,← Finset.sum_div,
    ← Int.cast_sum,h,Int.cast_zero,zero_div]

theorem second (j k : Fin 3) :
    ∑ y, prob y * (sign (y j) * sign (y k)) = (if k=j then (4:ℝ)/3 else 0) - 1/3 := by
  have e (y : X) (a : Fin 3) : sign (y a) = (s y a : ℝ) := by simp [s,sign]
  simp only [prob,e,div_mul_eq_mul_div,← mul_assoc,← Int.cast_mul,
    ← Finset.sum_div,← Int.cast_sum]
  rw [show (∑ y, allowed y * s y j * s y k) = cov6 j k from rfl,covariance.2.1]
  by_cases h : j=k
  · subst k; norm_num
  · norm_num [h,Ne.symm h]

theorem entry (i l : Fin m) (j k : Fin 3) :
    cov (processed q) (finProdFinEquiv (i,j)) (finProdFinEquiv (l,k)) =
      if l=i then (if k=j then (4:ℝ)/3 else 0) - 1/3 else 0 := by
  let f := fun (b : Fin m) (z : X) => prob z *
    ((if b=i then sign (z j) else 1)*(if b=l then sign (z k) else 1))
  have e (y : Row (m*3)) : uniformAverage (processed q) y *
      (sign (y (finProdFinEquiv (i,j))) * sign (y (finProdFinEquiv (l,k)))) =
      ∏ b, f b (blocks m y b) := by
    simp only [f,Finset.prod_mul_distrib,Finset.prod_ite_eq',Finset.mem_univ,ite_true,productLaw]
    rfl
  simp only [cov,e]
  rw [factor]
  by_cases h : l=i
  · subst l
    rw [Finset.prod_eq_single i]
    · simpa [f] using second j k
    · intro b _ hb
      simp [f,hb,probSum]
    · simp
  · rw [ite_eq_right h]
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    simp [f,Ne.symm h,first]

theorem component (a : Fin (m*3)) (i : Fin m) (j : Fin 3) :
    let v := fun k : Fin 3 => U (processed q) (finProdFinEquiv (i,k)) a
    ev (processed q) a * v j = 4/3 * v j - (1/3)*∑ k, v k := by
  dsimp only
  rw [← eigen,← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
  simp only [entry,ite_mul,zero_mul]
  rw [Finset.sum_eq_single i]
  · simp [sub_mul,ite_mul,Finset.sum_sub_distrib,Finset.mul_sum]
  · intro l _ hl
    simp [hl]
  · simp

theorem alternatives (a : Fin (m*3)) :
    ev (processed q) a = 4/3 ∨ ev (processed q) a = 1/3 := by
  by_cases h : ev (processed q) a = 4/3
  · exact Or.inl h
  right
  obtain ⟨b,hb⟩ : ∃ b, U (processed q) b a ≠ 0 := by
    by_contra! hh
    have he := col (processed q) a a
    simp [hh] at he
  obtain ⟨⟨i,j⟩,rfl⟩ := finProdFinEquiv.surjective b
  let v := fun k : Fin 3 => U (processed q) (finProdFinEquiv (i,k)) a
  have hv (k : Fin 3) : v k = v j := by
    apply sub_eq_zero.mp
    apply (mul_eq_zero.mp (show (ev (processed q) a - 4/3) * (v k - v j) = 0 by
      unfold v
      linarith only [component q a i k,component q a i j])).resolve_left (sub_ne_zero.mpr h)
  have es : (∑ k, v k) = 3 * v j := by
    rw [Finset.sum_congr rfl (fun k _ => hv k)]
    simp
  have hm := component q a i j
  change ev (processed q) a * v j = 4/3 * v j - (1/3)*∑ k, v k at hm
  rw [es] at hm
  apply mul_right_cancel₀ (show v j ≠ 0 from hb)
  linarith only [hm]

theorem largest (hm : 0 < m) : IsGreatest (Set.range (ev (processed q))) (4/3) := by
  constructor
  · by_contra h
    have he (a : Fin (m*3)) : ev (processed q) a = 1/3 :=
      (alternatives q a).resolve_left (fun e => h ⟨a,e⟩)
    let i : Fin (m*3) := ⟨0,by omega⟩
    have ht := expand (processed q) i i
    rw [diag_one] at ht
    simp only [form,he,mul_assoc,← Finset.mul_sum,row,ite_true] at ht
    norm_num at ht
  · rintro _ ⟨a,rfl⟩
    rcases alternatives q a with h|h
    · exact h.le
    · rw [h]
      norm_num
end Preprint.Triple
