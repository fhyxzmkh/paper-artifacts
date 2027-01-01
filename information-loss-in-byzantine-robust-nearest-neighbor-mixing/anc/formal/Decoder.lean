import Moments
open Finset
noncomputable section
namespace NNM
variable {ι Ω E : Type} [Fintype ι] [DecidableEq ι] [Fintype Ω]
    [NormedAddCommGroup E] [NormedSpace ℝ E]
def risk (w : Ω → ℝ) (Z : Ω → E) (M : E) (k : ℕ) :=
  ∑ i, w i * ‖Z i - M‖^k

-- The decoder can use any fixed common auxiliary observation, folded into dec.
theorem decoder_lower (D U : Finset ι) (S : ι → Finset ι)
    (dis : ∀ i ∈ D, i ∉ U) (budget : 3*U.card ≤ Fintype.card ι)
    (sz : D.card = U.card) (rows : ∀ i, (S i).card + U.card = Fintype.card ι)
    (a b cross : ℝ) (ha : 0 ≤ a) (hc : 0 < cross) (hc' : cross < 1)
    (balance : ∀ i, ((S i).card : ℝ)*a = U.card*b)
    (nearest : ∀ i, Closest (distBlock D U cross) i (S i))
    (B : E) (T : ι → E) (pos : 0 < (Uᶜ.card : ℝ))
    (w : Ω → ℝ) (wp : ∀ i, 0 ≤ w i) (wn : ∑ i, w i = 1)
    (dec : (ι → E) → Ω → E) :
    let err := fun (v : E) (k : ℕ) =>
      let x := sample (sig U a b) v T
      risk w (dec (fun i => avg (S i) x)) (avg Uᶜ x) k
    a*‖B‖ ≤ max (err B 1) (err (-B) 1) ∧
    (a*‖B‖)^2 ≤ max (err B 2) (err (-B) 2) := by
  have eq := erased D U S dis budget sz rows a b cross hc hc' balance nearest B T
  have mu := honest_mean (E:=E) Uᶜ U a b pos (fun _ h => mem_compl.mp h)
  dsimp only
  rw [eq,mu B T,mu (-B) T]
  unfold risk
  constructor
  · apply finite_risk w wp wn
    intro i
    simp only [pow_one]
    exact (pair_losses B _ _ a ha).1
  · apply finite_risk w wp wn
    intro i
    exact (pair_losses B _ _ a ha).2

theorem sign_gram (P x y u v : ℝ) :
    P*(-x)*(-y)+u*v = P*x*y+u*v ∧ |-x - -y| = |x-y| := by
  exact ⟨by ring,by rw [show -x - -y = -(x-y) by ring,abs_neg]⟩

theorem iso_swap (a b L : ℝ) (ha : 0 ≤ a) (hb : a ≤ b) (lp : 0 < L) :
    (|a-b|,|a|) = (|b-a|,a) ∧
    1 < 1+(b+|b-2*a|)*L ∨ b = 0 := by
  by_cases h : b = 0
  · exact Or.inr h
  left
  constructor
  · rw [abs_sub_comm,abs_of_nonneg ha]
  · have : 0 < b := lt_of_le_of_ne (ha.trans hb) (Ne.symm h)
    have : 0 < (b+|b-2*a|)*L := by positivity
    linarith
end NNM
