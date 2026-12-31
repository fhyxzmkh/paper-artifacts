import V8Math.IndividualBatch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {N m r : ℕ} {ε L : ℝ} {δ : (Fin m → ℝ) → ℝ}

theorem QueryStrategy.fits_static (q : QueryStrategy N m)
    (h : ∀ a x, q.policy.rows (a,x) = q.policy.rows (a,0)) (hr : 0 < r) :
    q.Fits r := by
  refine ⟨{ count := fun j _ => if j=0 then 0 else m
            meas := fun _ => measurable_const
            start := fun _ => rfl
            bounded := fun _ _ => by split <;> omega
            grows := fun _ _ => by split <;> split <;> omega
            before := fun _ a y z _ => ⟨rfl,fun i _ => congrFun ((h a z).trans (h a y).symm) i⟩
            done := fun _ i hi => by simp [hr.ne'] at hi;omega }⟩

theorem batch_le_fixed (N m : ℕ) (hr : 0 < r) (ε : ℝ) :
    batchMinimax N m r ε ≤ fixedMinimax N m ε := by
  unfold fixedMinimax linearMinimax
  refine le_csInf (planRisks_nonempty (show noConstraint 0 from trivial) _ _) ?_
  rintro _ ⟨a,d,hd,rfl⟩
  let q := constantStrategy a d
  have h : q.Fits r := q.fits_static (fun _ _ => rfl) hr
  apply (batch_le h ε).trans_eq
  simp only [q,QueryStrategy.risk,QueryStrategy.losses,QueryStrategy.loss_input,
    planLosses,constantStrategy_output a d hd]
  rfl

def staticQuery (B : Fin m → Fin N → ℝ) (md : Measurable δ) : QueryStrategy N m where
  seed := noSeed
  policy := ⟨fun _ => B,measurable_const,fun _ _ _ _ _ => rfl⟩
  decode := δ ∘ Prod.snd
  meas := md.comp measurable_snd

theorem staticQuery_loss (B : Fin m → Fin N → ℝ) (md : Measurable δ) (μ : ℝ)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    (staticQuery B md).loss μ P =
      ∫ x, (clipLocation (δ (fun j => rowRead (B j) x))-μ)^2 ∂copies P N := by
  let q := staticQuery B md
  have he (z : q.seed.space × (Fin N → ℝ)) : q.output z =
      clipLocation (δ (fun j => rowRead (B j) z.2)) := by
    have hh : q.policy.record z = fun j => rowRead (B j) z.2 := funext fun j => q.policy.record_eq z j
    change clipLocation (δ (q.policy.record z)) = _
    rw [hh]
  rw [QueryStrategy.loss_input]
  change (∫ z, (q.output z-μ)^2 ∂q.seed.law.prod (copies P N)) = _
  simp_rw [he]
  rw [integral_fun_snd (fun x => (clipLocation (δ (fun j => rowRead (B j) x))-μ)^2),
    probReal_univ,one_smul]

theorem static_subset_le (he : 0 ≤ ε) (hr : 0 < r) (B : Fin m → Fin N → ℝ)
    (hB : ∀ j i, B j i = 0 ∨ B j i = 1) (md : Measurable δ)
    (h : ∀ μ ∈ Icc (-1:ℝ) 1, ∀ P, InBand μ ε P →
      (∫ x, (clipLocation (δ (fun j => rowRead (B j) x))-μ)^2 ∂copies P N) ≤ L) :
    subsetMinimax N m r ε ≤ L := by
  have hf := (staticQuery B md).fits_static (fun _ _ => rfl) hr
  apply (subset_le hf (fun _ => hB) _).trans
  apply QueryStrategy.risk_le _ he
  intro μ hμ P hp
  let _ := hp.1
  rw [staticQuery_loss]
  exact h μ hμ _ hp

end
end V8.RealModel
