import RateSlab
import PairLoss
open Matrix Finset
noncomputable section
namespace NNM

variable {I : Type} [Fintype I]
def nuclear (X : Sq I) : ℝ := (best_exists X).choose

lemma nuclear_gain (X A : Sq I) (h : A ∈ ballSq I) :
    gain X A ≤ nuclear X := (best_exists X).choose_spec.2.2 A h

lemma gain_diff (X Y A : Sq I) : gain (X-Y) A = gain X A - gain Y A := by
  simp [gain,sub_mul,sum_sub_distrib]

lemma gain_flip (X A : Sq I) : gain X (-A) = -gain X A := by
  simp [gain,sum_neg_distrib]

theorem slab_losses (P : ℕ) (a u : ℝ) (ha : 0 ≤ a) (Z : Panel P) :
    let l := nuclear (Z - slab P a u)
    let r := nuclear (Z - slab P (-a) u)
    2*(P*a) ≤ l+r ∧ 2*(P*a)^2 ≤ l^2+r^2 := by
  let A := slab P 1 0
  have ok : A ∈ ballSq (Fin P ⊕ Unit) := by
    unfold A slab
    rw [one_smul,zero_smul]
    exact joint_ball _ _ (fun v => by simp) zero_sq
  have neg : -A ∈ ballSq (Fin P ⊕ Unit) := by
    intro v
    simpa [neg_mulVec] using ok v
  have e (x : ℝ) : gain (slab P x u) A = P*x := by
    rw [slab,gain_tail]
    simp [A,slab,blockPair,toBlocks₁₁,gain,Matrix.one_apply]
  have l := nuclear_gain (Z-slab P a u) _ neg
  have r := nuclear_gain (Z-slab P (-a) u) _ ok
  rw [gain_flip,gain_diff,e] at l
  rw [gain_diff,e] at r
  dsimp only
  have h : 2*(P*a) ≤ nuclear (Z-slab P a u)+nuclear (Z-slab P (-a) u) := by linarith
  refine ⟨h,?_⟩
  nlinarith only [pow_le_pow_left₀ (by positivity) h 2,
    sq_nonneg (nuclear (Z-slab P a u)-nuclear (Z-slab P (-a) u))]
end NNM
