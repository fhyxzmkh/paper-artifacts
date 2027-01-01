import Game
import Weights
open Finset
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

-- t is the minimum of ||D||/F(D). The proof uses only the two obligations
-- from spectral analysis: a bound for all finite laws, and a matching pair.
theorem minimax_ratio (X A : Set E) (N : E → ℝ) (t : ℝ)
    (pos : ∀ x ∈ X, 0 < N x) (nonneg : 0 ≤ t)
    (hom : ∀ (r : ℝ), 0 < r → ∀ x, N (r • x) = r*N x)
    (kx : IsCompact (convexHull ℝ (normalized X N)))
    (ha : A.Nonempty) (ca : Convex ℝ A) (ka : IsCompact A)
    (cap : ∀ x, ∀ a ∈ A, ⟪x,a⟫ ≤ N x)
    (attain : ∀ x, ∃ a ∈ A, ⟪x,a⟫ = N x)
    (F : E → ℝ)
    (moment : ∀ (ι : Type) [Fintype ι] (p : ι → ℝ) (x : ι → E),
      (∀ i, 0 ≤ p i) → ∑ i, p i = 1 → (∀ i, x i ∈ X) →
      (∑ i, p i*N (x i)) ≤ F (∑ i, p i • x i) ∧
      t * F (∑ i, p i • x i) ≤ N (∑ i, p i • x i))
    (D U V : E) (hu : U ∈ X) (hv : V ∈ X)
    (pair : U+V = (2:ℝ) • D) (nu : N U = F D) (nv : N V = F D)
    (opt : N D = t * F D) :
    (∃ a ∈ A, ∀ x ∈ X, t ≤ ⟪x,a⟫ / N x) ∧
    (∀ b ∈ A, min (⟪U,b⟫ / N U) (⟪V,b⟫ / N V) ≤ t) := by
  have h : (normalized X N).Nonempty := ⟨_,U,hu,rfl⟩
  obtain ⟨d,hd,a,am,_,pay,_⟩ := game_value _ A N h kx ha ca ka cap attain
  obtain ⟨ι,fi,p,x,hp,sp,hx,rfl⟩ := (reweight X N pos d).mp hd
  have mass : 0 < ∑ i, p i * N (x i) := total_pos p _ hp (fun i => pos _ (hx i)) sp
  have b := moment ι p x hp sp hx
  constructor
  · refine ⟨a,am,?_⟩
    intro y hy
    have low := pay _ ⟨y,hy,rfl⟩
    rw [hom _ (inv_pos.mpr mass),real_inner_smul_left,←div_eq_inv_mul,
        ←div_eq_inv_mul] at low
    exact le_trans ((le_div_iff₀ mass).mpr
      ((mul_le_mul_of_nonneg_left b.1 nonneg).trans b.2)) low
  · intro b hb
    have e := cap (U+V) b hb
    rw [inner_add_left,pair,hom 2 (by norm_num),opt] at e
    by_contra! ge
    have u := (lt_div_iff₀ (pos U hu)).mp (lt_min_iff.mp ge).1
    have v := (lt_div_iff₀ (pos V hv)).mp (lt_min_iff.mp ge).2
    rw [nu] at u
    rw [nv] at v
    linarith
end NNM
