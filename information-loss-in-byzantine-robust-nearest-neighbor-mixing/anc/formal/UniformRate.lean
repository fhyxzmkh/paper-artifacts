import RateEndpoint
open Finset MeasureTheory
noncomputable section
namespace NNM
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

def panelDist {P : ℕ} (X : ι → Panel P) (i j : ι) := Real.sqrt (energy (X i-X j))

theorem nuclear_frobenius_rate (P : ℕ) (hp : 0 < P) (D U : Finset ι)
    (dis : ∀ i ∈ D, i ∉ U) (budget : 3*U.card ≤ Fintype.card ι)
    (sz : D.card = U.card) (pf : 0 < U.card)
    (rule : (ι → ι → ℝ) → ι → Finset ι)
    (rows : ∀ X : ι → Panel P, ∀ i, (rule (panelDist X) i).card + U.card = Fintype.card ι)
    (near : ∀ X : ι → Panel P, ∀ i, Closest (panelDist X) i (rule (panelDist X) i))
    (μ : Measure Ω) [IsProbabilityMeasure μ]
    (dec : (ι → Finset ι) → (ι → Panel P) × (ι → ι → Panel P) → Ω → Panel P)
    (C K : ℝ) :
    let h := (Uᶜ.card:ℝ)
    let f := (U.card:ℝ)
    let m := ((Uᶜ \ D).card:ℝ)
    let err := fun (X : ι → Panel P) (k : ℕ) ω =>
      let S := rule (panelDist X)
      nuclear (dec S (recordSq S X) ω - center Uᶜ X)^k
    (∀ X k, (k=1 ∨ k=2) → Integrable (err X k) μ) →
    (∀ X, (∫ ω, err X 1 ω ∂μ) ≤ C * (pairSum Uᶜ X/(h*(h-1)))) →
    (∀ X, (∫ ω, err X 2 ω ∂μ) ≤ K * (devSum Uᶜ X/h)) →
    Real.sqrt (3/4)*Real.sqrt P*(h-1)/(2*m) ≤ C ∧ (3/4)*P*f/m ≤ K := by
  intro h f m err integ first second
  have hu : D ⊆ Uᶜ := fun i hi => mem_compl.mpr (dis i hi)
  have ph : 1 < h := by
    unfold h
    exact_mod_cast (show 1 < Uᶜ.card by rw [card_compl]; omega)
  have pm : 0 < m := by
    unfold m
    exact_mod_cast (show 0 < (Uᶜ \ D).card by rw [card_sdiff_of_subset hu,card_compl]; omega)
  have pf' : 0 < f := by unfold f; exact_mod_cast pf
  have hh : 0 < h := by linarith
  apply panel_endpoint
  intro t pt lt
  let b := t/Real.sqrt P
  let a := f*b/h
  obtain ⟨ha,gap,bal,r1,r2⟩ := panel_constants P h f m t (by positivity) ph pf' pm pt lt
  let X := gang P U a b (level D U)
  let S := rule (panelDist (X 1))
  have minus : rule (panelDist (X (-1))) = S := by
    unfold S
    congr 1
    funext i j
    unfold X panelDist
    rw [slab_distance _ _ _ _ _ (-1) (by norm_num),slab_distance _ _ _ _ _ 1 (by norm_num)]
  obtain ⟨_,_,mom,low⟩ := panel_lower P D U S dis budget sz (rows (X 1)) a b ha gap bal hh
    (near (X 1)) μ (dec S)
  have risk (k : ℕ) (hk : k=1 ∨ k=2) : (P*a)^k ≤
      max (∫ ω, err (X 1) k ω ∂μ) (∫ ω, err (X (-1)) k ω ∂μ) := by
    have e := integ (X (-1)) k hk
    simp only [err,minus] at e ⊢
    exact low k hk (integ (X 1) k hk) e
  have l (s : ℝ) : (∫ ω, err (X s) 1 ω ∂μ) ≤ C*(2*m*f/(h*(h-1))) := by
    have e := first (X s)
    rw [(mom s).1] at e
    exact e
  have u (s : ℝ) : (∫ ω, err (X s) 2 ω ∂μ) ≤ K*(m*f/h^2) := by
    have e := second (X s)
    rw [(mom s).2] at e
    convert e using 1
    unfold m f h
    ring
  constructor
  · have e := (risk 1 (.inl rfl)).trans (max_le (l 1) (l (-1)))
    rw [pow_one] at e
    exact le_of_mul_le_mul_right (r1.ge.trans e) (by have : 0 < h-1 := sub_pos.mpr ph; positivity)
  · have e := (risk 2 (.inr rfl)).trans (max_le (u 1) (u (-1)))
    exact le_of_mul_le_mul_right (r2.ge.trans e) (by positivity)
end NNM
