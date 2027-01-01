import IsoMix
open Matrix Finset
noncomputable section
namespace NNM

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem iso_exact (P : ℕ) (p : 0 < P) (D U : Finset ι)
    (dis : ∀ i ∈ D, i ∉ U) (budget : 3*U.card ≤ Fintype.card ι)
    (sz : D.card = U.card) (pf : 0 < U.card)
    (a b : ℝ) (ha : 0 < a) (ab : 2*a ≤ b) :
    let H := Uᶜ
    let v := b*Real.sqrt P + ((H.card:ℝ)-2*U.card)/(2*H.card)
    let X := doubleX P U (tips D U) a b
    pair_loss (center H (X 1)) (center H (X (-1))) v (a*Real.sqrt P/v) := by
  intro H v X
  have u : 2*U.card ≤ H.card := by unfold H; rw [card_compl]; omega
  have h : 0 < (H.card:ℝ) := by exact_mod_cast (show 0 < H.card by omega)
  have dh : ∀ i ∈ H, i ∉ U := fun _ hi => mem_compl.mp hi
  have eq : nuclear (center H (tips D U)) = ((H.card:ℝ)-2*U.card)/(2*H.card) := by
    rw [tips_center H D U dh (fun i hi => mem_compl.mpr (dis i hi)) h,sz,(tiny_size _ _).2]
    have g : (2:ℝ)*U.card ≤ H.card := by exact_mod_cast u
    rw [abs_zero,add_zero,abs_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))]
    ring
  have e := twin_action P p (center H (tips D U)) a b ha (by linarith)
  rw [eq] at e
  unfold X
  rw [double_mean _ _ _ _ _ _ _ dh h,double_mean _ _ _ _ _ _ _ dh h,one_mul,neg_one_mul]
  exact e

omit [Fintype ι] in
theorem iso_nuclear_sep (P : ℕ) (p : 0 < P) (D U : Finset ι)
    (a b s : ℝ) (hb : 0 < b) (hs : s=1 ∨ s= -1) (i j k : ι)
    (hi : i ∉ U) (hj : j ∉ U) (hk : k ∈ U) :
    let X := doubleX P U (tips D U) a b s
    nuclear (X i-X j) ≤ 1 ∧ 1 < nuclear (X i-X k) := by
  dsimp only [doubleX]
  rw [twin_nuclear _ p,twin_nuclear _ p]
  have zero : nuclear (0 : Tiny) = 0 := best_unique ⟨⟨0,zero_sq,by simp [gain]⟩,by intros; simp [gain]⟩
  constructor
  · by_cases di : i ∈ D <;> by_cases dj : j ∈ D <;>
      norm_num [zero,sig,hi,hj,tips,di,dj,tiny_diff,(tiny_size _ _).2]
  · have pos : 0 < (|b-a-a|+|b|)*Real.sqrt P := by
      rw [abs_of_pos hb]
      positivity
    have e : |s*sig U a b i-s*sig U a b k| = |b| := by
      rw [←mul_sub]
      simp only [sig,hi,hk,ite_true,ite_false,sub_zero,sub_sub_cancel,abs_mul]
      rcases hs with rfl|rfl <;> norm_num
    rw [e,ite_eq_right hi,ite_eq_left hk]
    by_cases di : i ∈ D <;> norm_num [tips,di,hi,hk,tiny_diff,(tiny_size _ _).2] <;> linarith
end NNM
