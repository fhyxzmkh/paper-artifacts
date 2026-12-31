import V8Math.TargetBudget
import V8Math.StaticQuery
import V8Math.FreshList

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 180000

namespace V8.RealModel
noncomputable section

theorem leastBudget_exists_of_le {feasible : ℕ → Prop} {M : ℕ}
    (hM : leastBudget feasible ≤ (M : WithTop ℕ)) :
    ∃ m ≤ M, leastBudget feasible = (m : WithTop ℕ) ∧ feasible m := by
  classical
  obtain ⟨m,hm,hp⟩ := leastBudget_le_iff.mp hM
  have h : ∃ k, feasible k := ⟨m,hp⟩
  refine ⟨Nat.find h,(Nat.find_min' h hp).trans hm,?_,Nat.find_spec h⟩
  simp [leastBudget,h]

/-- Adding unused reports preserves an individual-read risk bound and keeps the
measurements in one fixed batch of subset rows, including when the decoder has a seed. -/
theorem subset_individual_prefix {N m r : ℕ} (hm : m ≤ N) (hr : 0 < r) (ε : ℝ) :
    subsetMinimax N m r ε ≤ individualMinimax m ε := by
  change _ ≤ sInf (individualRisks m ε)
  refine le_csInf ⟨_,noSeed,fun _ => 0,measurable_const,rfl⟩ ?_
  rintro _ ⟨a,δ,h,rfl⟩
  let e : Fin m ↪ Fin N := Fin.castLEEmb hm
  let q : QueryStrategy N m :=
    { seed := a
      policy := ⟨fun _ j => unitRow (e j),measurable_const,fun _ _ _ _ _ => rfl⟩
      decode := δ ∘ Prod.swap
      meas := h.comp measurable_swap }
  have hq : q.Fits r := q.fits_static (fun _ _ => rfl) hr
  have hs : q.Subsets := by
    intro _ i j
    change unitRow (e i) j = 0 ∨ unitRow (e i) j = 1
    by_cases he : e i = j
    · exact Or.inr (by simp [unitRow,he])
    · exact Or.inl (by simp [unitRow,he])
  apply (subset_le hq hs ε).trans_eq
  have he (μ : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
      q.loss μ P = ∫ z, (clipLocation (δ z)-μ)^2 ∂(copies P m).prod a.law := by
    have hrecord (z : a.space × (Fin N → ℝ)) :
        q.policy.record z = fun i => z.2 (e i) := by
      funext i
      exact (q.policy.record_eq z i).trans (rowRead_unit (e i) z.2)
    rw [QueryStrategy.loss_input]
    let G := fun z : a.space × (Fin m → ℝ) => (clipLocation (δ z.swap)-μ)^2
    have hG : Measurable G :=
      ((measurable_const.max ((h.comp measurable_swap).min measurable_const)).sub_const μ).pow_const 2
    have houtput (z : a.space × (Fin N → ℝ)) : (q.output z-μ)^2 =
        G (z.1,fun i => z.2 (e i)) := by
      change (clipLocation (δ (q.policy.record z,z.1))-μ)^2 = _
      rw [hrecord]
      rfl
    simp_rw [houtput]
    have hsub := (MeasurePreserving.id a.law).prod (sublist_law P e)
    have ee : (∫ z : a.space × (Fin N → ℝ), G (z.1,fun i => z.2 (e i))
        ∂a.law.prod (copies P N)) = ∫ z, G z ∂a.law.prod (copies P m) :=
      (preserved_integral hsub hG).symm
    change (∫ z : a.space × (Fin N → ℝ), G (z.1,fun i => z.2 (e i))
        ∂a.law.prod (copies P N)) = _
    rw [ee]
    exact integral_prod_swap (μ := copies P m) (ν := a.law)
      (fun z => (clipLocation (δ z)-μ)^2)
  unfold QueryStrategy.risk
  apply congrArg sSup
  ext x
  constructor
  · rintro ⟨μ,hu,P,hp,rfl⟩
    let _ := hp.1
    exact ⟨μ,hu,P,hp,he _ _⟩
  · rintro ⟨μ,hu,P,hp,rfl⟩
    let _ := hp.1
    exact ⟨μ,hu,P,hp,(he _ _).symm⟩

theorem targetQueryBudget_le_of_reports {N m r : ℕ} {ε δ : ℝ}
    (hm : m ≤ N) (hr : 0 < r) (hp : targetReportBudget ε δ = (m : WithTop ℕ)) :
    targetQueryBudget N r ε δ ≤ (m : WithTop ℕ) := by
  have h := (batch_le_subset N m r ε).trans (subset_individual_prefix hm hr ε)
  exact leastBudget_le_iff.mpr ⟨m,le_rfl,hm,h.trans (leastBudget_spec hp)⟩

end
end V8.RealModel

