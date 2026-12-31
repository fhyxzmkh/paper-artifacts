import V8Math.MeasurableTransition
import V8Math.ScreenMarkJoint

open MeasureTheory ProbabilityTheory Set
set_option autoImplicit false
set_option maxHeartbeats 430000

namespace V8.RealModel.ScreenGrid
noncomputable section

theorem stableSort_fiber_meas {X : Type} [MeasurableSpace X] {n : ℕ}
    {key : X → Fin n → ℝ} (hk : ∀ i, Measurable (fun x => key x i))
    (σ : Equiv.Perm (Fin n)) :
    MeasurableSet {x | Tuple.sort (key x) = σ} := by
  have hEq : {x | Tuple.sort (key x) = σ} =
      {x | Monotone (key x ∘ σ)} ∩ {x | IsStable (key x) σ} := by
    ext x
    change Tuple.sort (key x) = σ ↔ Monotone (key x ∘ σ) ∧ IsStable (key x) σ
    exact (eq_comm (a := Tuple.sort (key x)) (b := σ)).trans Tuple.eq_sort_iff
  rw [hEq]
  have hMono : {x | Monotone (key x ∘ σ)} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x | i ≤ j → key x (σ i) ≤ key x (σ j)} := by
    ext x
    simp [Monotone,Function.comp_apply]
  have hStable : {x | IsStable (key x) σ} =
      ⋂ i : Fin n, ⋂ j : Fin n, {x | i ≤ j → key x (σ i) = key x (σ j) → σ i ≤ σ j} := by
    ext x
    simp [IsStable]
  refine (show MeasurableSet {x | Monotone (key x ∘ σ)} from ?_).inter ?_
  · rw [hMono]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i ≤ j
    · simpa only [hij,true_implies] using measurableSet_le (hk (σ i)) (hk (σ j))
    · simp [hij]
  · rw [hStable]
    apply MeasurableSet.iInter
    intro i
    apply MeasurableSet.iInter
    intro j
    by_cases hij : i ≤ j
    · by_cases hs : σ i ≤ σ j
      · simp [hs]
      · have h : {x | i ≤ j → key x (σ i) = key x (σ j) → σ i ≤ σ j} =
            ({x | key x (σ i) = key x (σ j)}ᶜ : Set X) := by
          ext x
          simp [hij,hs]
        rw [h]
        exact (measurableSet_eq_fun (hk (σ i)) (hk (σ j))).compl
    · simp [hij]

theorem stableSort_inverse_meas {X : Type} [MeasurableSpace X] {n : ℕ}
    {key : X → Fin n → ℝ} (hk : ∀ i, Measurable (fun x => key x i)) (i : Fin n) :
    Measurable (fun x : X => (Tuple.sort (key x)).symm i) := by
  let _ : Finite (Equiv.Perm (Fin n)) :=
    Finite.of_injective (fun p : Equiv.Perm (Fin n) => (p : Fin n → Fin n)) Equiv.coe_fn_injective
  apply measurable_to_countable'
  intro j
  have h : (fun x : X => (Tuple.sort (key x)).symm i) ⁻¹' {j} =
      ⋃ σ : Equiv.Perm (Fin n), if σ.symm i = j then {x | Tuple.sort (key x) = σ} else ∅ := by
    ext x
    constructor
    · intro hx
      have hx' : (Tuple.sort (key x)).symm i = j := hx
      exact mem_iUnion.mpr ⟨Tuple.sort (key x),by simp [hx']⟩
    · intro hx
      obtain ⟨σ,hσ⟩ := mem_iUnion.mp hx
      by_cases hj : σ.symm i = j
      · have he : Tuple.sort (key x) = σ := by simpa only [ite_eq_left hj,mem_ofPred_eq] using hσ
        change (Tuple.sort (key x)).symm i = j
        rw [he,hj]
      · simp [hj] at hσ
  rw [h]
  apply MeasurableSet.iUnion
  intro σ
  split_ifs
  · exact stableSort_fiber_meas hk σ
  · exact MeasurableSet.empty

def undoStableSort {X A : Type} {n : ℕ} (key : X → Fin n → ℝ)
    (z : X × (Fin n → A)) (i : Fin n) : A :=
  z.2 ((Tuple.sort (key z.1)).symm i)

theorem undoStableSort_at_rank {X A : Type} {n : ℕ} (key : X → Fin n → ℝ)
    (z : X × (Fin n → A)) (i : Fin n) :
    undoStableSort key z (Tuple.sort (key z.1) i) = z.2 i := by
  simp only [undoStableSort,Equiv.symm_apply_apply]

theorem undoStableSort_meas {X A : Type} [MeasurableSpace X] [MeasurableSpace A] {n : ℕ}
    {key : X → Fin n → ℝ} (hk : ∀ i, Measurable (fun x => key x i)) :
    Measurable (undoStableSort (A := A) key) := by
  apply Measurable.of_eval
  intro i
  have hEval : Measurable (fun p : Fin n × (Fin n → A) => p.2 p.1) := by
    apply measurable_from_prod_countable_right
    intro j
    exact measurable_pi_apply j
  exact hEval.comp (((stableSort_inverse_meas hk i).comp measurable_fst).prodMk measurable_snd)

theorem undoStableSort_fixed_law {X A : Type} [MeasurableSpace A] {n : ℕ}
    (key : X → Fin n → ℝ) (P : Measure A) [IsProbabilityMeasure P] (x : X) :
    MeasurePreserving (fun z => undoStableSort key (x,z))
      (Measure.pi (fun _ : Fin n => P)) (Measure.pi (fun _ : Fin n => P)) := by
  let σ := Tuple.sort (key x)
  let e := MeasurableEquiv.piCongrLeft (fun _ : Fin n => A) σ
  have he : (fun z => undoStableSort key (x,z)) = e := by
    funext z i
    have h := MeasurableEquiv.piCongrLeft_apply_apply (β := fun _ : Fin n => A) σ z (σ.symm i)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm
  rw [he]
  exact measurePreserving_piCongrLeft (α := fun _ : Fin n => A) (fun _ => P) σ

def undoTwoStableSorts {X A B : Type} {n : ℕ} (k₁ k₂ : X → Fin n → ℝ)
    (z : X × (Fin n → A) × (Fin n → B)) :
    X × (Fin n → A) × (Fin n → B) :=
  (z.1,undoStableSort k₁ (z.1,z.2.1),undoStableSort k₂ (z.1,z.2.2))

theorem undoTwoStableSorts_law {X A B : Type}
    [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B] {n : ℕ}
    {k₁ k₂ : X → Fin n → ℝ} (h₁ : ∀ i, Measurable (fun x => k₁ x i))
    (h₂ : ∀ i, Measurable (fun x => k₂ x i))
    (Q : Measure X) (P₁ : Measure A) (P₂ : Measure B) [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    let M := Q.prod ((Measure.pi (fun _ : Fin n => P₁)).prod (Measure.pi (fun _ : Fin n => P₂)))
    MeasurePreserving (undoTwoStableSorts k₁ k₂) M M := by
  have m₁ : Measurable (fun z : X × (Fin n → A) × (Fin n → B) =>
      undoStableSort k₁ (z.1,z.2.1)) :=
    (undoStableSort_meas h₁).comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))
  have m₂ : Measurable (fun z : X × (Fin n → A) × (Fin n → B) =>
      undoStableSort k₂ (z.1,z.2.2)) :=
    (undoStableSort_meas h₂).comp (measurable_fst.prodMk (measurable_snd.comp measurable_snd))
  exact keep_transition (m₁.prodMk m₂)
    (fun x => (undoStableSort_fixed_law k₁ P₁ x).prod (undoStableSort_fixed_law k₂ P₂ x))

theorem restoredMarkInputs_law {X A B : Type} [MeasurableSpace X] [MeasurableSpace A] [MeasurableSpace B]
    {n : ℕ} {k₁ k₂ : (Fin n → X) → Fin n → ℝ}
    (h₁ : ∀ i, Measurable (fun x => k₁ x i)) (h₂ : ∀ i, Measurable (fun x => k₂ x i))
    (Q : Measure X) (P₁ : Measure A) (P₂ : Measure B)
    [IsProbabilityMeasure Q] [IsProbabilityMeasure P₁] [IsProbabilityMeasure P₂] :
    MeasurePreserving (fun (z : (Fin n → X) × (Fin n → A) × (Fin n → B)) i =>
      (z.1 i,undoStableSort k₁ (z.1,z.2.1) i,undoStableSort k₂ (z.1,z.2.2) i))
      ((Measure.pi (fun _ : Fin n => Q)).prod ((Measure.pi (fun _ : Fin n => P₁)).prod
        (Measure.pi (fun _ : Fin n => P₂))))
      (Measure.pi (fun _ : Fin n => Q.prod (P₁.prod P₂))) := by
  have h := undoTwoStableSorts_law h₁ h₂ (Measure.pi (fun _ : Fin n => Q)) P₁ P₂
  have hA := (measurePreserving_arrowProdEquivProdArrow A B (Fin n) (fun _ => P₁) (fun _ => P₂)).symm
  have hB := (measurePreserving_arrowProdEquivProdArrow X (A×B) (Fin n)
    (fun _ => Q) (fun _ => P₁.prod P₂)).symm
  exact hB.comp (((MeasurePreserving.id (Measure.pi fun _ : Fin n => Q)).prod hA).comp h)

end
end V8.RealModel.ScreenGrid
