import SlabLoss
open Matrix Finset
noncomputable section
namespace NNM

variable {I J : Type} [Fintype I] [Fintype J]
lemma best_unique {D : Sq I} {b : ℝ} (h : bestSq D b) : nuclear D = b := by
  obtain ⟨A,ha,e⟩ := h.1
  obtain ⟨B,hb,g⟩ := (best_exists D).choose_spec.2.1
  exact le_antisymm (g.ge.trans (h.2 B hb)) (e.ge.trans (nuclear_gain D A ha))

def extendSq (P : ℕ) (D : Sq I) (a : ℝ) := blockPair D (a • (1 : Sq (Fin P)))

lemma extend_best (P : ℕ) (D : Sq I) (a : ℝ) :
    bestSq (extendSq P D a) (nuclear D + |a| *P) := by
  have e := (best_exists D).choose_spec.2
  rcases le_total 0 a with h|h
  · simpa [extendSq,abs_of_nonneg h,nuclear] using
      tail_best (J:=Fin P) D _ a 1 e h (by norm_num)
  · simpa [extendSq,abs_of_nonpos h,nuclear] using
      tail_best (J:=Fin P) D _ (-a) (-1) e (by linarith) (by norm_num)

lemma extend_energy (P : ℕ) (D : Sq I) (a : ℝ) :
    energy (extendSq P D a) = energy D + P*a^2 := by
  unfold energy extendSq
  rw [joint_gram]
  simp [trace,blockPair,Fintype.sum_sum_type,smul_smul,sq]

omit [Fintype I] in
lemma extend_sub (P : ℕ) (D F : Sq I) (a b : ℝ) :
    extendSq P D a - extendSq P F b = extendSq P (D-F) (a-b) := by
  rw [extendSq,extendSq,extendSq,joint_sub,sub_smul]

lemma extend_cross (P : ℕ) (D F : Sq I) (a b : ℝ) :
    (extendSq P D a)ᵀ * extendSq P F b = extendSq P (Dᵀ * F) (a*b) := by
  simp [extendSq,blockPair,fromBlocks_transpose,fromBlocks_multiply,smul_smul,mul_comm]

variable {ι : Type}
omit [Fintype I] in
lemma extend_center (P : ℕ) (D : ι → Sq I) (x : ι → ℝ) (H : Finset ι) :
    center H (fun i => extendSq P (D i) (x i)) =
      extendSq P (center H D) ((H.card:ℝ)⁻¹ * ∑ i ∈ H, x i) := by
  ext (i|i) (j|j) <;> simp [extendSq,center,blockPair,Matrix.sum_apply,sum_mul,mul_sum,mul_assoc]

lemma unit_best (a : ℝ) : nuclear (a • (1 : Sq (Fin 1))) = |a| := by
  let s := if 0 ≤ a then (1:ℝ) else -1
  apply best_unique
  have h : s^2=1 := by unfold s; split <;> norm_num
  constructor
  · refine ⟨s • 1,?_,?_⟩
    · intro v; simp [Matrix.smul_mulVec,mul_pow,h]
    simp [gain,s]
    split <;> simp_all [abs_of_nonneg,abs_of_neg]
  intro A hA
  have g := entry_sq A hA 0 0
  simp [gain]
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (by
    rw [abs_le]; constructor <;> nlinarith))
end NNM
