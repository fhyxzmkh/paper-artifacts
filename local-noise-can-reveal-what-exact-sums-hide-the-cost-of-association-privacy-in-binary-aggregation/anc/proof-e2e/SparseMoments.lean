import SparseFaces
import SharpCore
set_option autoImplicit false
set_option maxHeartbeats 2400000
noncomputable section
namespace Preprint.Triple
open Paper Sprint Filter Topology
variable {m : ℕ}

theorem basic : (∀ y, 0 ≤ allowed y) ∧ (∀ y, allowed (Sprint.neg y) = allowed y) ∧
    (∀ x y, |∑ i, s x i * s y i| ≤ 3) ∧ (∀ y, allowed y ^ 2 = allowed y) := by
  decide +kernel

theorem probNonneg (y : X) : 0 ≤ prob y := div_nonneg (by exact_mod_cast basic.1 y) (by norm_num)
theorem probSum : ∑ y, prob y = 1 := by
  unfold prob
  rw [← Finset.sum_div, ← Int.cast_sum, covariance.1]
  norm_num

theorem dotBound (x y : X) : |dot x y| ≤ 3 := by
  have e : dot x y = ((∑ i, s x i * s y i : ℤ) : ℝ) := by
    simp [dot,sign,s]
  rw [e]
  exact_mod_cast basic.2.2.1 x y

def bound (m : ℕ) (a : ℝ) := a^4 + 54*m*a^2 + 81*(3*(m:ℝ)^2 - 2*m)

theorem step (x : X) (a : ℝ) :
    ∑ y, prob y * bound m (a + dot x y) ≤ bound (m+1) a := by
  let e : X ≃ X := ⟨Sprint.neg,Sprint.neg, by intro y;funext i;simp [Sprint.neg],
    by intro y;funext i;simp [Sprint.neg]⟩
  have hr : (∑ y, prob y * bound m (a + dot x y)) =
      ∑ y, prob y * bound m (a - dot x y) := by
    rw [← Equiv.sum_comp e]
    apply Finset.sum_congr rfl
    intro y _
    change prob (Sprint.neg y) * bound m (a + dot x (Sprint.neg y)) = _
    rw [dot_neg,← sub_eq_add_neg]
    simp only [prob,basic.2.1]
  have h (y : X) :
      prob y * bound m (a + dot x y) + prob y * bound m (a - dot x y) ≤
        prob y * (2 * bound (m+1) a) := by
    rw [← mul_add]
    apply mul_le_mul_of_nonneg_left _ (probNonneg _)
    have h2 : (dot x y)^2 ≤ 9 := by
      nlinarith [sq_abs (dot x y), dotBound x y,abs_nonneg (dot x y)]
    unfold bound
    push_cast
    nlinarith only [show (dot x y)^4 ≤ 81 by nlinarith [sq_nonneg (dot x y)],
      mul_le_mul_of_nonneg_left h2 (sq_nonneg a),
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg (α:=ℝ) m)]
  have ht := Finset.sum_le_sum (s:=Finset.univ) (fun y _ => h y)
  rw [Finset.sum_add_distrib,← hr, ← Finset.sum_mul,probSum,one_mul] at ht
  linarith

theorem blockMoment (x : Fin m → X) (a : ℝ) :
    (∑ y : Fin m → X, (∏ i, prob (y i)) * (a + ∑ i, dot (x i) (y i))^4) ≤ bound m a := by
  induction m generalizing a with
  | zero => simp [bound]
  | succ m ih =>
    rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => X)), Fintype.sum_prod_type]
    refine le_trans ?_ (step (m:=m) (x 0) a)
    apply Finset.sum_le_sum
    intro y _
    simp only [Fin.consEquiv,Equiv.coe_fn_mk,Fin.prod_univ_succ,Fin.sum_univ_succ,
      Fin.cons_zero,Fin.cons_succ,mul_assoc,← add_assoc,← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (ih (fun i => x i.succ) (a + dot (x 0) y)) (probNonneg _)

theorem fourthBound (q : MaskLaw (m*3)) :
    fourth (processed q) ≤ 81*(3*(m:ℝ)^2 - 2*m) := by
  have h (x : Row (m*3)) :
      (∑ y, uniformAverage (processed q) y * dot x y ^ 4) ≤ 81*(3*(m:ℝ)^2 - 2*m) := by
    have hd (y : Row (m*3)) : dot x y = ∑ i, dot (blocks m x i) (blocks m y i) := by
      unfold dot
      rw [← Equiv.sum_comp finProdFinEquiv,Fintype.sum_prod_type]
      rfl
    simp_rw [productLaw,hd]
    have h0 := blockMoment (blocks m x) 0
    rw [← Equiv.sum_comp (blocks m)] at h0
    simpa [bound] using h0
  have hh : ∑ x, uniformAverage (processed q) x = 1 := by
    simp_rw [productLaw]
    rw [factor (fun _ => prob)]
    simp [probSum]
  unfold fourth
  have hp (x : Row (m*3)) : 0 ≤ uniformAverage (processed q) x := by
    rw [productLaw]
    exact Finset.prod_nonneg fun _ _ => probNonneg _
  exact (Finset.sum_le_sum (s:=Finset.univ) (fun x _ =>
    mul_le_mul_of_nonneg_left (h x) (hp x))).trans_eq (by rw [← Finset.sum_mul,hh,one_mul])

theorem conditions {b : ℕ → ℕ} (q : ∀ j, MaskLaw (b j * 3))
    (hp : ∀ j, 0 < b j * 3) (ht : Tendsto (fun j => b j * 3) atTop atTop) :
    Spectral.S (fun j => processed (q j)) ∧ Balanced.Overlap (fun j => processed (q j)) := by
  have h : ∀ᶠ j in atTop, fourth (processed (q j)) ≤ 27 * ((↑(b j * 3):ℝ)^2) := by
    filter_upwards with j
    apply le_trans (fourthBound _)
    push_cast
    nlinarith [Nat.cast_nonneg (α:=ℝ) (b j)]
  exact ⟨Spectral.of_fourth hp h, CorePaper.overlap_of_fourth hp ht h⟩
end Preprint.Triple
