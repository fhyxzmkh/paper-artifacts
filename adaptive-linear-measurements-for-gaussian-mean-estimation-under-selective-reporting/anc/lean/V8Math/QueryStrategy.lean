import V8Math.CalendarTranscript
import V8Math.FixedPairRisk
import V8Math.RecordRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure QueryStrategy (N m : ℕ) where
  seed : QuerySeed
  policy : LinearPolicy (Fin N) m seed.space
  decode : seed.space × (Fin m → ℝ) → ℝ
  meas : Measurable decode

variable {N m r : ℕ} {ε μ : ℝ} {P : Measure ℝ}

namespace QueryStrategy

variable (q : QueryStrategy N m)

def Fits (r : ℕ) := Nonempty (BatchCalendar q.policy r)

def Subsets := ∀ z j i, q.policy.rows z j i = 0 ∨ q.policy.rows z j i = 1

def action (z : q.seed.space × (Fin m → ℝ)) := clipLocation (q.decode z)
def output := q.action ∘ q.policy.transcript
def recordLaw := q.policy.iidLaw q.seed.law
def loss (μ : ℝ) (P : Measure ℝ) := ∫ z, (q.action z-μ)^2 ∂q.recordLaw P
def losses (ε : ℝ) := {x : ℝ | ∃ μ ∈ Icc (-1:ℝ) 1, ∃ P, InBand μ ε P ∧ x = q.loss μ P}
def risk (ε : ℝ) := sSup (q.losses ε)

theorem action_meas : Measurable q.action :=
  measurable_const.max (q.meas.min measurable_const)

theorem bounded : UniformBound q.action :=
  ⟨1,zero_le_one,fun _ => abs_le.mpr (clipLocation_mem _)⟩

theorem output_meas : Measurable q.output := q.action_meas.comp q.policy.transcript_meas

theorem loss_input (μ : ℝ) (P : Measure ℝ) :
    q.loss μ P = ∫ z, (q.output z-μ)^2 ∂planLaw (Fin N) q.seed P := by
  rw [loss,recordLaw,LinearPolicy.iidLaw,integral_map q.policy.transcript_meas.aemeasurable
    ((q.action_meas.sub_const μ).pow_const 2).aestronglyMeasurable]
  rfl

theorem loss_int (μ : ℝ) (P : Measure ℝ) [IsProbabilityMeasure P] :
    Integrable (fun z => (q.action z-μ)^2) (q.recordLaw P) := by
  let _ : IsProbabilityMeasure (q.recordLaw P) := q.policy.iidLaw_prob q.seed.law P
  exact (q.bounded.sub (UniformBound.const μ)).sq.integrable
    ((q.action_meas.sub_const _).pow_const _)

theorem loss_range (hμ : μ ∈ Icc (-1:ℝ) 1) (P : Measure ℝ) [IsProbabilityMeasure P] :
    q.loss μ P ∈ Icc (0:ℝ) 4 := by
  let _ : IsProbabilityMeasure (q.recordLaw P) := q.policy.iidLaw_prob q.seed.law P
  refine ⟨integral_nonneg (fun _ => sq_nonneg _),?_⟩
  have h (z : q.seed.space × (Fin m → ℝ)) : (q.action z-μ)^2 ≤ 4 := by
    have ht : q.action z ∈ Icc (-1:ℝ) 1 := clipLocation_mem _
    nlinarith [ht.1,ht.2,hμ.1,hμ.2]
  exact (integral_mono (q.loss_int μ P) (integrable_const 4) h).trans_eq (by simp)

theorem loss_le (hμ : μ ∈ Icc (-1:ℝ) 1) (hp : InBand μ ε P) : q.loss μ P ≤ q.risk ε := by
  have hb : q.losses ε ⊆ Icc (0:ℝ) 4 := by
    rintro _ ⟨t,ht,P,hP,rfl⟩
    let _ := hP.1
    exact q.loss_range ht _
  exact le_csSup (bddAbove_Icc.mono hb) ⟨μ,hμ,P,hp,rfl⟩

theorem risk_le {L : ℝ} (he : 0 ≤ ε)
    (h : ∀ μ ∈ Icc (-1:ℝ) 1, ∀ P, InBand μ ε P → q.loss μ P ≤ L) : q.risk ε ≤ L := by
  refine csSup_le ⟨_,0,⟨by norm_num,by norm_num⟩,_,gaussian_in_band 0 he,rfl⟩ ?_
  rintro _ ⟨t,ht,P,hP,rfl⟩
  exact h t ht P hP

theorem risk_nn (ε : ℝ) : 0 ≤ q.risk ε := by
  apply Real.sSup_nonneg
  rintro _ ⟨_,_,_,_,rfl⟩
  exact integral_nonneg fun _ => sq_nonneg _

end QueryStrategy

end
end V8.RealModel
