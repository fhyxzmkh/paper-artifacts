import StrictContinuity
open Filter Topology
open Finset MeasureTheory
noncomputable section
namespace NNM
variable {ι Ω : Type} [Fintype ι] [DecidableEq ι] [MeasurableSpace Ω]

theorem strict_frobenius_rate (P : ℕ) (hp : 0 < P) (D U : Finset ι)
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
    (∀ X k, strictPanel X → (k=1 ∨ k=2) → Integrable (err X k) μ) →
    (∀ X, strictPanel X → (∫ ω, err X 1 ω ∂μ) ≤ C * (pairSum Uᶜ X/(h*(h-1)))) →
    (∀ X, strictPanel X → (∫ ω, err X 2 ω ∂μ) ≤ K * (devSum Uᶜ X/h)) →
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
  let v := level D U
  let X (ε : ℝ) := gang P U a b (jitter v ε)
  have even (s : ℝ) : Continuous (fun ε => pairSum Uᶜ (X ε s)) ∧
      Continuous (fun ε => devSum Uᶜ (X ε s)) := path_moments _ _ _ _ _ _ _
  let L (s ε : ℝ) := C * (pairSum Uᶜ (X ε s)/(h*(h-1)))
  let V (s ε : ℝ) := K * (devSum Uᶜ (X ε s)/h)
  have bounds : ∀ᶠ ε in 𝓝[>] (0:ℝ),
      P*a ≤ max (L 1 ε) (L (-1) ε) ∧ (P*a)^2 ≤ max (V 1 ε) (V (-1) ε) := by
    filter_upwards [strict_path P U a b 1 v,strict_path P U a b (-1) v,
      path_order P U a b v] with ε ep em order
    let S := rule (panelDist (X ε 1))
    have g : ∀ i, Closest (panelDist (gang P U a b v 1)) i (S i) := by
      intro i j hj k hk
      by_contra! lt
      have u := order i k j (by rwa [jitter_zero])
      exact u.not_ge (near (X ε 1) i j hj k hk)
    have rs := rows (X ε 1)
    have inc := slab_included P D U S dis budget sz rs a b gap g
    have eq (s : ℝ) (hs : s=1 ∨ s= -1) :
        rule (panelDist (X ε s)) = S := by
      rcases hs with rfl|rfl
      · rfl
      · exact congrArg rule (path_eq P U a b _).symm
    have sameRec : recordSq S (X ε 1) = recordSq S (X ε (-1)) := by
      apply Prod.ext
      · funext i
        exact slab_cancel _ _ _ _ _ _ (inc i) (by
          rw [show (S i).card = Uᶜ.card by rw [card_compl]; have := rs i; unfold S; omega]
          exact bal)
      · exact funext fun i => funext fun j => gang_cross _ _ _ _ _ i j
    have low (k : ℕ) (hk : k=1 ∨ k=2) : (P*a)^k ≤
        max (∫ ω, err (X ε 1) k ω ∂μ) (∫ ω, err (X ε (-1)) k ω ∂μ) := by
      have l := integ (X ε 1) k ep hk
      have r := integ (X ε (-1)) k em hk
      have mean (s : ℝ) : center Uᶜ (X ε s) =
          slab P (s*a) ((Uᶜ.card:ℝ)⁻¹ * ∑ i ∈ Uᶜ, jitter v ε i) :=
        slab_mean _ _ _ _ _ _ _ (fun _ h => mem_compl.mp h) hh
      simp only [err,eq 1 (.inl rfl),eq (-1) (.inr rfl),sameRec,mean,one_mul,neg_one_mul] at l r ⊢
      exact slab_law μ _ _ _ ha _ k hk l r
    have l := low 1 (.inl rfl)
    rw [pow_one] at l
    exact ⟨l.trans (max_le_max (first _ ep) (first _ em)),
      (low 2 (.inr rfl)).trans (max_le_max (second _ ep) (second _ em))⟩
  have cl (s : ℝ) : Continuous (L s) := continuous_const.mul ((even s).1.div_const _)
  have cv (s : ℝ) : Continuous (V s) := continuous_const.mul ((even s).2.div_const _)
  have l : P*a ≤ max (L 1 0) (L (-1) 0) := ge_of_tendsto
    ((cl 1).max (cl (-1))).continuousWithinAt (bounds.mono fun _ e => e.1)
  have r : (P*a)^2 ≤ max (V 1 0) (V (-1) 0) := ge_of_tendsto
    ((cv 1).max (cv (-1))).continuousWithinAt (bounds.mono fun _ e => e.2)
  have mo (s : ℝ) : pairSum Uᶜ (X 0 s) = 2*m*f ∧ devSum Uᶜ (X 0 s) = m*f/h := by
    unfold X
    rw [jitter_zero]
    have e := slab_moments P D U Uᶜ hu (fun _ hi => mem_compl.mp hi) a b s hh
    rw [sz] at e
    exact e
  simp only [L,(mo _).1,max_self] at l
  simp only [V,(mo _).2,max_self] at r
  constructor
  · exact le_of_mul_le_mul_right (r1.ge.trans l) (by have : 0 < h-1 := sub_pos.mpr ph; positivity)
  · have u : (P*a)^2 ≤ K*(m*f/h^2) := by convert r using 1; ring
    exact le_of_mul_le_mul_right (r2.ge.trans u) (by positivity)
end NNM
