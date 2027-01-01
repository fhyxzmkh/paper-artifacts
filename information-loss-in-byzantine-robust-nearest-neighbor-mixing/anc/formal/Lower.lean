import Collision
open Finset
noncomputable section
namespace NNM
variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

-- Block distances normalized by T. The third type lies between the other two.
def level (D U : Finset ι) (i : ι) : ℝ :=
  if i ∈ U then 1/2 else if i ∈ D then 1 else 0
def distBlock (D U : Finset ι) (cross : ℝ) (i j : ι) :=
  if i ∈ U then (if j ∈ U then 0 else cross)
  else if j ∈ U then cross else |level D U i - level D U j|

theorem erased (D U : Finset ι) (S : ι → Finset ι)
    (dis : ∀ i ∈ D, i ∉ U) (budget : 3*U.card ≤ Fintype.card ι)
    (sz : D.card = U.card) (rows : ∀ i, (S i).card + U.card = Fintype.card ι)
    (a b cross : ℝ) (hc : 0 < cross) (hc' : cross < 1)
    (balance : ∀ i, ((S i).card : ℝ)*a = U.card*b)
    (nearest : ∀ i, Closest (distBlock D U cross) i (S i))
    (B : E) (T : ι → E) :
    (fun i => avg (S i) (sample (sig U a b) B T)) =
    (fun i => avg (S i) (sample (sig U a b) (-B) T)) := by
  have card : (D ∪ U).card = D.card + U.card :=
    card_union_of_disjoint (disjoint_left.mpr (fun {i} hi => dis i hi))
  have inc : ∀ i, U ⊆ S i := by
    apply include_U (D ∪ U)ᶜ D U _ S _ _ _ _ _ _ _ _ nearest
    · intro i
      simp only [mem_compl,mem_union]
      exact or_iff_not_imp_left.mpr (fun h => Classical.byContradiction h)
    · intro i hi
      exact ⟨fun hd => dis i hd hi,by simp [hi]⟩
    · intro i; rw [compl_compl,card]; have := rows i; omega
    · intro i; rw [card_compl]; have := rows i; omega
    · intro i; have := rows i; omega
    · intro i hi k hk j hj
      simp only [mem_compl,mem_union,not_or] at hi
      simp [distBlock,level,hi.1,hi.2,hk,hj,dis j hj,hc']
    · intro i hi k hk j hj
      simp only [mem_compl,mem_union,not_or] at hj
      simp [distBlock,level,hj.1,hj.2,hk,hi,dis i hi,hc']
    · intro i hi k hk j hj
      simp [distBlock,hi,hk,hj,hc]
  funext i
  exact mixed_same U _ a b (inc i) (balance i) B T

theorem ratios (h f m t K R V a : ℝ) (p : 1 < h) (pf : 0 < f) (pm : 0 < m)
    (r : R = 2*m*f/(h*(h-1))) (v : V = m*f/h^2) (bal : h*a=f*t*K) :
    a = t*K*(h-1)/(2*m)*R ∧ a^2 = t^2*K^2*f/m*V := by
  have hp : 0 < h := by linarith
  rw [r,v,show a=f*t*K/h from (eq_div_iff hp.ne').mpr (by linarith)]
  have : 0 < h-1 := by linarith
  constructor <;> field_simp

theorem iso_gap (a b : ℝ) (ha : 0 ≤ a) (hb : 0 < b) (ab : 2*a ≤ b)
    (small : b < 1/2) :
    0 < 1/2+b^2+(b-2*a)^2 ∧ 1/2+b^2+(b-2*a)^2 < 1 := by
  constructor
  · positivity
  · nlinarith [mul_nonneg ha (show 0 ≤ b-a by linarith)]

-- Shared spectral-ball reward: first block has opposite signs.
theorem action (a c x y : ℝ) (p : 0 < a+c) (hy : y ≤ c) :
    a/(a+c) ≤ max (1-(y+x)/(a+c)) (1-(y-x)/(a+c)) ∧
    1-c/(a+c) = a/(a+c) := by
  constructor
  · rcases le_total 0 x with h | h
    · apply le_trans _ (le_max_right _ _)
      field_simp
      linarith
    · apply le_trans _ (le_max_left _ _)
      field_simp
      linarith
  · field_simp
    ring
end NNM

