import SquareBall
open Matrix Finset
noncomputable section
namespace NNM

variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]

def bestSq (D : Sq I) (b : ℝ) : Prop :=
  (∃ A ∈ ballSq I, gain D A = b) ∧ (∀ A ∈ ballSq I, gain D A ≤ b)

lemma zero_sq : (0 : Sq I) ∈ ballSq I := by
  intro v
  simp
  positivity

lemma best_exists (D : Sq I) : ∃ b : ℝ, 0 ≤ b ∧ bestSq D b := by
  obtain ⟨A,h,e⟩ := square_winner D
  exact ⟨_,by simpa [gain] using e 0 zero_sq,⟨A,h,rfl⟩,e⟩

theorem tail_best (D : Sq I) (b c s : ℝ) (hb : bestSq D b)
    (hc : 0 ≤ c) (hs : s^2=1) :
    bestSq (blockPair D ((c*s) • (1 : Sq J))) (b+c*Fintype.card J) := by
  obtain ⟨⟨U,hU,e⟩,cap⟩ := hb
  have f : (s • (1 : Sq J)) ∈ ballSq J := by
    intro v
    simp [Matrix.smul_mulVec,mul_pow,hs]
  constructor
  · refine ⟨_,joint_ball U _ hU f,?_⟩
    rw [gain_tail]
    have eq : (blockPair U (s • (1 : Sq J))).toBlocks₁₁ = U := rfl
    rw [eq,e]
    simp [blockPair]
    <;> nlinarith [congrArg (fun r : ℝ => c * (Fintype.card J : ℝ) * r) hs]
  intro A hA
  rw [gain_tail]
  apply add_le_add (cap _ (head_ball _ hA))
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hc
  rw [mul_sum]
  calc
    _ ≤ ∑ _ : J, (1:ℝ) := by
      apply sum_le_sum
      intro i _
      nlinarith [entry_sq A hA (.inr i) (.inr i),sq_nonneg (s-A (.inr i) (.inr i))]
    _ = _ := by simp

def pair_loss (P N : Sq I) (v L : ℝ) : Prop :=
  bestSq P v ∧ bestSq N v ∧ 0 < v ∧
  (∃ A ∈ ballSq I, 1-gain P A/v = L ∧ 1-gain N A/v = L) ∧
  ∀ A ∈ ballSq I, L ≤ max (1-gain P A/v) (1-gain N A/v)

theorem exact_pair (D : Sq I) (b c : ℝ) (hb : bestSq D b)
    (hc : 0 ≤ c) (p : 0 < b+c*Fintype.card J) :
    pair_loss (blockPair D ((c*1) • (1 : Sq J))) (blockPair D ((c*(-1)) • (1 : Sq J)))
      (b+c*Fintype.card J) (c*Fintype.card J/(b+c*Fintype.card J)) := by
  refine ⟨tail_best _ _ _ _ hb hc (by norm_num),tail_best _ _ _ _ hb hc (by norm_num),p,?_,?_⟩
  · obtain ⟨U,u,e⟩ := hb.1
    refine ⟨_,joint_ball U (0 : Sq J) u zero_sq,?_⟩
    have eq : (blockPair U (0 : Sq J)).toBlocks₁₁ = U := rfl
    rw [gain_tail,gain_tail,eq,e]
    simp [blockPair]
    field_simp
    ring
  intro A h
  rw [gain_tail,gain_tail]
  have g := hb.2 _ (head_ball _ h)
  rw [le_max_iff]
  by_cases l : 0 ≤ c * ∑ j : J, A (.inr j) (.inr j)
  · right
    field_simp
    linarith
  · left
    field_simp
    linarith
end NNM
