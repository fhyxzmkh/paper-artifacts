import TopLists
open Finset Module
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

def corr (i j a b : Fin k) := ∑ p : Perm k, order p i j * order p a b

theorem relabel (g : Perm k) (i j a b : Fin k) :
    corr (g i) (g j) (g a) (g b) = corr i j a b := by
  exact Equiv.sum_comp (Equiv.mulRight g) (fun p => order p i j * order p a b)

theorem corr_flip (i j a b : Fin k) : corr i j b a = -corr i j a b := by
  unfold corr
  simp_rw [order_anti _ b a,mul_neg,sum_neg_distrib]

theorem corr_sym (i j a b : Fin k) : corr a b i j = corr i j a b :=
  sum_congr rfl fun _ _ => mul_comm _ _

theorem corr_off {i j a b : Fin k} (ha : a ≠ i) (ha' : a ≠ j) (hb : b ≠ i) (hb' : b ≠ j) :
    corr i j a b = 0 := by
  have h := relabel (Equiv.swap i j) a b i j
  rw [Equiv.swap_apply_of_ne_of_ne ha ha',Equiv.swap_apply_of_ne_of_ne hb hb',
    Equiv.swap_apply_left,Equiv.swap_apply_right,corr_flip,corr_sym i j a b] at h
  linarith

theorem corr_diag {i j : Fin k} (h : i ≠ j) :
    corr i j i j = (Fintype.card (Perm k):ℝ) := by
  have he (p : Perm k) : order p i j * order p i j = 1 := by
    rcases lt_or_gt_of_ne (p.injective.ne h) with h|h <;> simp [order,h,h.not_gt]
  simp [corr,he]

theorem order_three (p : Perm k) {i j a : Fin k} (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j) :
    order p i j * order p i a + order p j i * order p j a +
      order p a i * order p a j = 1 := by
  have h1 := p.injective.ne h
  have h2 := p.injective.ne hi
  have h3 := p.injective.ne hj
  rw [order_anti p i j, order_anti p i a, order_anti p j a]
  unfold order
  split_ifs <;> first | omega | norm_num

theorem corr_three {i j a : Fin k} (h : i ≠ j) (hi : a ≠ i) (hj : a ≠ j) :
    3 * corr i j i a = (Fintype.card (Perm k):ℝ) := by
  have he := sum_congr (s₁ := (univ : Finset (Perm k))) rfl (fun p _ => order_three p h hi hj)
  rw [sum_add_distrib,sum_add_distrib,sum_const,card_univ,nsmul_eq_mul,mul_one] at he
  change corr i j i a + corr j i j a + corr a i a j = _ at he
  have h1 := relabel (Equiv.swap i j) i j i a
  rw [Equiv.swap_apply_of_ne_of_ne hi hj,Equiv.swap_apply_left,Equiv.swap_apply_right] at h1
  have h2 := relabel (Equiv.swap i a) i a i j
  rw [Equiv.swap_apply_of_ne_of_ne h.symm hj.symm,Equiv.swap_apply_left,Equiv.swap_apply_right,
    corr_sym i j i a] at h2
  linarith

def pole (i j v : Fin k) : ℝ := (if v = i then 1 else 0) - (if v = j then 1 else 0)

omit [Fintype E] in
theorem corr_row {l r : E → Fin k} (hs : Simple l r) (e f : E) :
    3 * corr (l e) (r e) (l f) (r f) =
    (Fintype.card (Perm k):ℝ) * ((if f = e then 1 else 0) +
      (pole (l e) (r e) (l f) - pole (l e) (r e) (r f))) := by
  have he := hs.distinct e
  have hf := hs.distinct f
  by_cases h : f = e
  · subst f
    rw [corr_diag he]
    simp [pole,he,he.symm]; ring
  rw [ite_eq_right h,zero_add]
  by_cases h1 : l f = l e
  · have hn : r f ≠ r e := fun h2 => h (hs.unique f e h1 h2)
    rw [← h1] at he
    rw [← h1, corr_three he hf.symm hn]
    simp [pole,he,hf.symm,hn]
  by_cases h2 : l f = r e
  · have hn := hs.directed f e h2
    rw [← h2] at he
    have hh := corr_three he.symm hf.symm hn
    rw [← h2,corr_sym,corr_flip,corr_sym]
    simp [pole,he.symm,hf.symm,hn]
    linarith
  by_cases h3 : r f = l e
  · rw [corr_flip (l e) (r e) (r f) (l f),h3]
    simp [pole,h1,h2,he]
    linarith [corr_three he h1 h2]
  by_cases h4 : r f = r e
  · rw [h4,corr_flip (l e) (r e) (r e) (l f),corr_sym,corr_flip,corr_sym]
    simp [pole,h1,h2,he.symm]
    linarith [corr_three he.symm h2 h1]
  simp [corr_off h1 h2 h3 h4,pole,h1,h2,h3,h4]

def ordVec (l r : E → Fin k) (p : Perm k) : Vec E := fun e => order p (l e) (r e)

theorem order_moment {l r : E → Fin k} (hs : Simple l r) (x : Vec E)
    (hx : ∀ g : Fin k → ℝ, pairing x (fun e => g (l e) - g (r e)) = 0) :
    3 * ∑ p : Perm k, (pairing x (ordVec l r p))^2 =
      Fintype.card (Perm k) * pairing x x := by
  have row (e : E) : 3 * ∑ p : Perm k, ordVec l r p e * pairing x (ordVec l r p) =
      (Fintype.card (Perm k):ℝ) * x e := by
    simp only [pair_eq,ordVec,mul_sum]
    rw [sum_comm]
    have h := hx (pole (l e) (r e))
    rw [pair_eq] at h
    calc
      _ = ∑ f, x f * (3 * corr (l e) (r e) (l f) (r f)) := by
        apply sum_congr rfl;intro f _
        unfold corr
        simp only [mul_sum]
        apply sum_congr rfl;intro p _
        ring
      _ = _ := by
        simp only [corr_row hs,mul_left_comm (x _) (Fintype.card (Perm k):ℝ),← mul_sum]
        simp only [mul_add,sum_add_distrib,h,add_zero,mul_ite,mul_one,mul_zero,sum_ite_eq',mem_univ,ite_true]
  conv_lhs =>
    arg 2;arg 2;ext p
    rw [sq]
    lhs; rw [pair_eq]
  simp only [sum_mul,mul_sum]
  rw [sum_comm]
  conv_rhs => rw [pair_eq,mul_sum]
  apply sum_congr rfl;intro e _
  rw [mul_left_comm,← row e]
  simp only [mul_sum]
  apply sum_congr rfl;intro p _
  ring

#print axioms order_moment
end Wd
end Certificate