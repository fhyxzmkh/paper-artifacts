import V8Math.FixedBasis
import V8Math.FixedPairRisk

open MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

/-- Extend the orthonormal basis of the realized row span to the budgeted number of rows. -/
theorem exists_padded_rows {N m k : ℕ} (hk : k ≤ m) (hm : m ≤ N)
    {b : Fin k → Fin N → ℝ} (ho : OrthoRows b) :
    ∃ B : Fin m → Fin N → ℝ, OrthoRows B ∧ ∀ j : Fin k, B (Fin.castLE hk j) = b j := by
  classical
  let v (i : Fin N) : EuclideanSpace ℝ (Fin N) :=
    if hi : i.val < k then WithLp.toLp 2 (b ⟨i.val, hi⟩) else 0
  let S : Set (Fin N) := {i | i.val < k}
  have hv : Orthonormal ℝ (S.domRestrict v) := by
    rw [orthonormal_iff_ite]
    intro i j
    let i' : Fin k := ⟨i.val.val, i.property⟩
    let j' : Fin k := ⟨j.val.val, j.property⟩
    have he : i' = j' ↔ i = j := by
      constructor
      · intro h
        exact Subtype.ext (Fin.ext (congrArg (fun t : Fin k => t.val) h))
      · intro h
        cases h
        rfl
    have hi : S.domRestrict v i = WithLp.toLp 2 (b i') :=
      dite_eq_left i.property
    have hj : S.domRestrict v j = WithLp.toLp 2 (b j') :=
      dite_eq_left j.property
    rw [hi, hj, PiLp.inner_apply]
    simpa only [RCLike.inner_apply, conj_trivial, rowRead, mul_comm, he] using ho i' j'
  have hdim : Module.finrank ℝ (EuclideanSpace ℝ (Fin N)) = Fintype.card (Fin N) :=
    finrank_euclideanSpace
  obtain ⟨C, hC⟩ := Orthonormal.exists_orthonormalBasis_extension_of_card_eq
    (v := v) (s := S) hdim hv
  have hcast : Function.Injective (Fin.castLE hm) := fun _ _ h => Fin.ext (congrArg (fun t : Fin N => t.val) h)
  have hsub := C.orthonormal.comp (Fin.castLE hm) hcast
  refine ⟨fun i => (C (Fin.castLE hm i)).ofLp, ?_, ?_⟩
  · intro i j
    have h := orthonormal_iff_ite.mp hsub i j
    rw [PiLp.inner_apply] at h
    by_cases hij : i = j <;> simpa [hij, RCLike.inner_apply, rowRead, pow_two, mul_comm] using h
  · intro j
    let w := Fin.castLE hm (Fin.castLE hk j)
    have hj : w ∈ S := j.isLt
    have hw : v w = WithLp.toLp 2 (b j) := dite_eq_left (show w.val < k from j.isLt)
    change (C w).ofLp = b j
    simp only [hC w hj, hw, WithLp.ofLp_toLp]

/-- A fixed-design pairwise Bayes lower bound need only be verified on orthonormal rows of
exactly the budgeted size, even when the original plan is rank deficient and random. -/
theorem fixed_pair_lower_of_padded {N m : ℕ} (hm : m ≤ N) {P Q : Measure ℝ} {h ε L : ℝ}
    (hh : h ∈ Icc (-1:ℝ) 1) (hp : InBand h ε P) (hq : InBand (-h) ε Q)
    (hl : ∀ (B : Fin m → Fin N → ℝ), OrthoRows B → ∀ ψ : (Fin m → ℝ) → ℝ,
      Measurable ψ → (∀ y, ψ y ∈ Icc (-1:ℝ) 1) →
      L ≤ (squareRisk P h (fixedOutput B ψ) + squareRisk Q (-h) (fixedOutput B ψ))/2) :
    L ≤ fixedMinimax N m ε := by
  apply fixed_pair_lower hh hp hq
  intro A δ md bd
  obtain ⟨k, hk, b, ho, hb⟩ := exists_ortho_rows A
  rw [Fintype.card_fin] at hk
  obtain ⟨ψ, mψ, bψ, hψ⟩ := fixedOutput_transfer hb md bd
  obtain ⟨B, hB, hrows⟩ := exists_padded_rows hk hm ho
  let f : (Fin m → ℝ) → (Fin k → ℝ) := fun x i => x (Fin.castLE hk i)
  have mf : Measurable f := Measurable.of_eval fun i => measurable_pi_apply (Fin.castLE hk i)
  have he : fixedOutput b ψ = fixedOutput B (ψ ∘ f) := by
    funext x
    apply congrArg ψ
    funext i
    change rowRead (b i) x = rowRead (B (Fin.castLE hk i)) x
    rw [hrows]
  rw [hψ, he]
  exact hl B hB (ψ ∘ f) (mψ.comp mf) fun y => bψ (f y)

end
end V8.RealModel
