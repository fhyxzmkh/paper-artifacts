import V8Math.BatchCalendar

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory

variable {S I : Type} [MeasurableSpace S] [Fintype I] {n l : ℕ} {v : NNReal}
    {ρ s τ r b : ℝ} {g : ℝ → ℝ}


namespace BatchCalendar
variable {d : LinearPolicy I n S}

def enrich (c : BatchCalendar d l) (u : S × (Fin n → ℝ)) :=
  (u,d.rows u,fun j : Fin l => c.count (j.val+1) u)

omit [Fintype I] in
theorem enrich_meas (c : BatchCalendar d l) : Measurable c.enrich :=
  measurable_id.prodMk (d.measurable.prodMk (Measurable.of_eval fun _ => c.meas _))

def law (c : BatchCalendar d l) (P : Measure S) (Q : Measure ℝ) :=
  (P.prod (Measure.pi fun _ : I => Q)).map (c.enrich ∘ d.transcript)

theorem law_eq (c : BatchCalendar d l) (P : Measure S) (Q : Measure ℝ) :
    c.law P Q = (d.iidLaw P Q).map c.enrich :=
  (Measure.map_map c.enrich_meas d.transcript_meas).symm

/-- Full transcript including the seed, all answers, realized rows and the
    cumulative counts at every batch boundary. The cost does not depend
    on the realized batch sizes. -/
theorem adaptive (c : BatchCalendar d (l+1)) (P : Measure S)
    [IsProbabilityMeasure P] (μ : ℝ) (hv : 1/2 ≤ (v:ℝ)) (hs : 0 < s) (hu : s ≤ 1/2)
    (mg : Measurable g) (hi : Integrable (fun w => w+g w) (gaussianReal 0 v))
    (hz : (∫ w, w+g w ∂gaussianReal 0 v) = 0) :
    klDiv (c.law P (smoothedObservation v μ s 0)) (c.law P (smoothedObservation v μ s g)) ≤
    adaptiveCost n (Fintype.card I) l v s g := by
  rw [c.law_eq,c.law_eq]
  exact paper_adapt_map (batches := l+1) d P μ hv hs hu (by omega) c.inBatches mg hi hz c.enrich_meas

def everyRow (d : LinearPolicy I n S) : BatchCalendar d n where
  count j _ := min j n
  meas _ := measurable_const
  start _ := by simp
  bounded _ _ := min_le_right _ _
  grows _ _ := min_le_min (Nat.le_succ _) le_rfl
  before j a y z he := by
    refine ⟨rfl,fun i hi => d.prior a z y i (fun k hk => he k ?_)⟩
    change k.val < i.val at hk
    omega
  done _ i hi := by omega

def fixed (d : LinearPolicy I n S) (h : ∀ a x, d.rows (a,x) = d.rows (a,0)) :
    BatchCalendar d 1 where
  count j _ := if j=0 then 0 else n
  meas _ := measurable_const
  start _ := rfl
  bounded j _ := by split <;> omega
  grows j _ := by split <;> split <;> omega
  before _ a y z _ := ⟨rfl,fun i _ => congrFun ((h a z).trans (h a y).symm) i⟩
  done _ i hi := by simp at hi;omega

end BatchCalendar

end
end V8.RealModel
