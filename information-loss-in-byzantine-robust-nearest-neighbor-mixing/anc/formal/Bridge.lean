import Tests
import Tangent
import SingularFrame
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {ι κ ρ E F H : Type} [Fintype ι] [Fintype κ] [Fintype ρ]
    [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [NormedAddCommGroup F] [InnerProductSpace ℝ F]
    [NormedAddCommGroup H] [InnerProductSpace ℝ H]

-- The Frobenius pairing of two real outer products, on actual matrix entries.
theorem outer_dot {α β : Type} [Fintype α] [Fintype β]
    (u x : α → ℝ) (v y : β → ℝ) :
    (∑ i, ∑ j, (u i*v j)*(x i*y j)) = (∑ i, u i*x i)*(∑ j, v j*y j) := by
  rw [sum_mul]
  apply sum_congr rfl
  intro i _
  rw [mul_sum]
  apply sum_congr rfl
  intro j _
  ring

-- Proposition 11 using singular decompositions and a residual frame.
-- No payoff inequality, spectral test bound, majorant or residual estimate
-- is assumed. The scale is arbitrary positive; feasibility of the scaled
-- action is a separate requirement for the decision game.
theorem spectral_bridge
    (P R : ι → H) (w : ι → ℝ) (D B : H)
    (a : κ → ι → ℝ) (test : κ → H)
    (G : ι → ι → ℝ) (hg : ∀ i j, G i j = ⟪R i,R j⟫)
    (e : ρ → H) (c : ρ → ι → ℝ) (unit : ∀ k, ‖e k‖ ≤ 1)
    (orth : ∀ i, ⟪testRows w D a test i - ∑ k, c k i • e k,R i⟫ = 0)
    (A : Set H) (N : H → ℝ) (n : ℕ)
    (radius : ∀ o ∈ A, ‖o‖^2 ≤ (n:ℝ))
    (neg : ∀ o ∈ A, -o ∈ A)
    (cap : ∀ m, ∀ o ∈ A, ⟪m,o⟫ ≤ N m)
    (attain : ∀ m, ∃ o ∈ A, ⟪m,o⟫ = N m)
    (M : H) (mean : M = combine w (fun i => P i+R i)) (norm : ‖M‖ = 1)
    (sm : 1 ≤ N M) (bg : N M ≤ Real.sqrt n)
    (t K scale : ℝ) (ht : 0 ≤ t) (sc : 0 < scale)
    (hk : 0 ≤ K) (kb : (n:ℝ)+2*N B+‖B‖^2 ≤ K^2)
    (outer : E → F → H)
    (factor : ∀ l r l' r', ⟪outer l r,outer l' r'⟫ = ⟪l,l'⟫*⟪r,r'⟫)
    (s d : κ → ℕ → ℝ) (u x : κ → ℕ → E) (v y : κ → ℕ → F)
    (sd : ∀ j, Antitone (s j)) (dd : ∀ j, Antitone (d j))
    (sn : ∀ j, s j n = 0) (dn : ∀ j, d j n = 0)
    (fu : ∀ j, frame n (u j)) (fv : ∀ j, frame n (v j))
    (fx : ∀ j, frame n (x j)) (fy : ∀ j, frame n (y j))
    (svd1 : ∀ j, test j = series n (s j) (u j) (v j) outer)
    (svd2 : ∀ j, combine (a j) (fun i => P i+R i) = series n (d j) (x j) (y j) outer) :
    let z := joint (testRows w D a test) P - (∑ k, gramCost G (c k)) -
      (∑ j, ∑ l ∈ range n, s j l*d j l) - t*K
    (t + min z (z/Real.sqrt n))/scale ≤ ⟪scale⁻¹ • (D+t • B),M⟫ / N M := by
  have maj := tangent A N n radius neg cap attain B M K norm hk kb
  subst M
  refine verified_action P R w D B a test (fun j => ∑ l ∈ range n, s j l*d j l)
    G hg e c unit orth t K _ (Real.sqrt n) scale ht sc sm bg ?_ maj
  intro j
  rw [svd1,svd2]
  exact frame_trace n _ _ _ _ _ _ (fu j) (fx j) (fv j) (fy j)
    (sd j) (dd j) (sn j) (dn j) outer factor
end NNM
