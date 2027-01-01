import FullDomain
import HullCompact
import FiberCompact
open Finset Module
open scoped RealInnerProductSpace
noncomputable section
namespace NNM
variable {n : ℕ} {E ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

def mixedSpan (X : ι → Rows n E) (W : ι → ι → ℝ) : Submodule ℝ E :=
  Submodule.span ℝ (Set.range fun ij : ι × Fin n => (combine (W ij.1) X) ij.2)

-- Appendix G. The two inequalities certify both the value and a two-point saddle law.
theorem conditional_value (hn : 0 < n) (X : ι → Rows n E) (W : ι → ι → ℝ) (w : ι → ℝ)
    (one : ‖combine w X‖ = 1)
    (width : finrank ℝ (mixedSpan X W) + n ≤ finrank ℝ E) :
    ∃ D : Rows n E, ‖D‖ ≤ 1 ∧ (∀ i, D i ∈ mixedSpan X W) ∧
      (∀ i, ⟪combine w X-D,combine (W i) X⟫ = 0) ∧ 0 < water hn D ∧
      (∀ Y : Rows n E, ‖Y‖ ≤ 1 →
        (∀ i, ⟪combine w X-Y,combine (W i) X⟫ = 0) →
        reward D / water hn D ≤ reward Y / water hn Y) ∧
      (∃ a ∈ actions n E, ∀ x ∈ possible X W w, reward D / water hn D ≤ ⟪x,a⟫ / reward x) ∧
      ∃ Z : Rows n E, D+Z ∈ possible X W w ∧ D-Z ∈ possible X W w ∧
        reward (D+Z) = water hn D ∧ reward (D-Z) = water hn D ∧
        ∀ b ∈ actions n E, (⟪D+Z,b⟫/reward (D+Z) + ⟪D-Z,b⟫/reward (D-Z))/2 ≤
          reward D / water hn D := by
  have obs (i : ι) (j : Fin n) : (combine (W i) X) j ∈ mixedSpan X W :=
    Submodule.subset_span (Set.mem_range_self (i,j))
  exact full_domain hn X W w one _ width obs
    (compact_hull _ (normalized_compact X W w one))
end NNM
