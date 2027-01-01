import SlabLaw
import SlabNear
import SlabMoments
open Finset MeasureTheory Matrix
noncomputable section
namespace NNM
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

def recordSq {P : ℕ} (S : ι → Finset ι) (X : ι → Panel P) :=
  (fun i => center (S i) X, fun i j => (X i)ᵀ * X j)

theorem panel_lower (P : ℕ) (D U : Finset ι) (S : ι → Finset ι)
    (dis : ∀ i ∈ D, i ∉ U) (budget : 3*U.card ≤ Fintype.card ι)
    (sz : D.card = U.card) (rows : ∀ i, (S i).card + U.card = Fintype.card ι)
    (a b : ℝ) (ha : 0 ≤ a) (gap : (P:ℝ)*b^2 < 3/4)
    (bal : (Uᶜ.card:ℝ)*a = U.card*b) (pos : 0 < (Uᶜ.card:ℝ))
    (near : ∀ i, Closest (fun j k => Real.sqrt (energy (gang P U a b (level D U) 1 j -
      gang P U a b (level D U) 1 k))) i (S i))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (dec : (ι → Panel P) × (ι → ι → Panel P) → Ω → Panel P) :
    let X := gang P U a b (level D U)
    let loss := fun (s : ℝ) (k : ℕ) ω =>
      nuclear (dec (recordSq S (X s)) ω - center Uᶜ (X s))^k
    recordSq S (X 1) = recordSq S (X (-1)) ∧
    (∀ s : ℝ, s^2=1 → ∀ i, Closest (fun j l => Real.sqrt (energy (X s j-X s l))) i (S i)) ∧
    (∀ s, pairSum Uᶜ (X s) = 2*((Uᶜ \ D).card : ℝ)*U.card ∧
      devSum Uᶜ (X s) = ((Uᶜ \ D).card:ℝ)*U.card/Uᶜ.card) ∧
    ∀ k : ℕ, (k=1 ∨ k=2) → Integrable (loss 1 k) μ → Integrable (loss (-1) k) μ →
      (P*a)^k ≤ max (∫ ω, loss 1 k ω ∂μ) (∫ ω, loss (-1) k ω ∂μ) := by
  intro X loss
  have inc := slab_included P D U S dis budget sz rows a b gap near
  have e : recordSq S (X 1) = recordSq S (X (-1)) := by
    apply Prod.ext
    · funext i
      exact slab_cancel _ _ _ _ _ _ (inc i) (by
        rw [show (S i).card = Uᶜ.card by rw [card_compl]; have := rows i; omega]; exact bal)
    · exact funext fun i => funext fun j => gang_cross _ _ _ _ _ i j
  have hd : ∀ i ∈ Uᶜ, i ∉ U := fun i h => mem_compl.mp h
  refine ⟨e,?_,?_,?_⟩
  · intro s hs
    simp only [X,slab_distance P D U a b s hs]
    simpa only [slab_distance P D U a b 1 (by norm_num)] using near
  · intro s
    have m := slab_moments P D U Uᶜ (fun i hi => mem_compl.mpr (dis i hi)) hd a b s pos
    rw [sz] at m
    exact m
  intro k hk
  have m (s : ℝ) : center Uᶜ (X s) =
      slab P (s*a) ((Uᶜ.card : ℝ)⁻¹ * ∑ i ∈ Uᶜ, level D U i) :=
    slab_mean _ _ _ _ _ _ _ hd pos
  simp only [loss,e,m,one_mul,neg_one_mul]
  exact fun hl hr => slab_law μ _ _ _ ha _ k hk hl hr
end NNM
