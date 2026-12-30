import Overlap
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Paper
namespace Sprint
variable {T : ℕ}

def faceMass (free : Finset (Fin T)) (fixed y : Row T) : ℝ :=
  ∏ i, if i ∈ free then (1/2:ℝ) else if y i = fixed i then 1 else 0

def Faces (Q : Channel T) (γ : ℝ) : Prop :=
  ∃ (I : Type) (_inst : Fintype I) (π : I → ℝ) (free : I → Finset (Fin T)) (fixed : I → Row T),
    (∀ i, 0 ≤ π i) ∧ (∑ i, π i) = 1 ∧
    (∀ y, uniformAverage Q y = ∑ i, π i * faceMass (free i) (fixed i) y) ∧
    ∀ j, γ ≤ ∑ i, if j ∈ free i then π i else 0

lemma face_univ (z y : Row T) :
    faceMass Finset.univ z y = 1/(Fintype.card (Row T):ℝ) := by
  simp [faceMass, Row]

lemma face_empty (z y : Row T) :
    faceMass ∅ z y = if y=z then 1 else 0 := by
  by_cases e : y=z
  · simp [e,faceMass]
  rw [ite_eq_right e]
  obtain ⟨j,hj⟩ : ∃ j, y j ≠ z j := by
    by_contra! he;exact e (funext he)
  exact Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj])

theorem floor_implies_faces {Q : Channel T} {γ : ℝ} (hγ : 0 ≤ γ)
    (h : ∀ y, γ ≤ uniformOutputDensity Q y) : Faces Q γ := by
  let c := (Fintype.card (Row T) : ℝ)
  have hc : 0 < c := cardPos T
  let π : Option (Row T) → ℝ := fun i => match i with
    | none => γ
    | some z => uniformAverage Q z - γ/c
  let free : Option (Row T) → Finset (Fin T) := fun i => match i with
    | none => Finset.univ
    | some _ => ∅
  let fixed : Option (Row T) → Row T := fun i => i.getD (fun _ => true)
  have g : ∑ y, uniformAverage Q y = 1 := by
    unfold uniformAverage; rw [← Finset.sum_div,Finset.sum_comm];simp [Channel.mass]
  refine ⟨Option (Row T),inferInstance,π,free,fixed,?_,?_,?_,?_⟩
  · rintro (_|z)
    · exact hγ
    · exact sub_nonneg.mpr ((div_le_iff₀ hc).mpr (by rw [mul_comm];exact h z))
  · rw [Fintype.sum_option]
    simp only [π,Finset.sum_sub_distrib,g,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    change γ + (1-c*(γ/c)) = 1
    field_simp
    ring
  · intro y
    rw [Fintype.sum_option]
    simp only [π,free,fixed,Option.getD_some,face_univ,face_empty,mul_ite,mul_one,mul_zero,
      Fintype.sum_ite_eq]
    unfold c
    ring
  · intro j
    rw [Fintype.sum_option]
    simp [π,free]

#print axioms floor_implies_faces
end Sprint
