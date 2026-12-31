import V8Math.LinearPolicy

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I S T : Type} [Fintype I] [MeasurableSpace S] [MeasurableSpace T] {n : ℕ}

theorem affine_answer (b l x y : I → ℝ) (s : ℝ) (h : rowRead b y = rowRead b x) :
    rowRead b (l + s • y) = rowRead b (l + s • x) := by
  rw [rowRead_snd_add,rowRead_snd_add,rowRead_snd_scale,rowRead_snd_scale,h]

theorem AdaptiveRows.affine {B : (I → ℝ) → Fin n → I → ℝ} (h : AdaptiveRows B)
    (l : I → ℝ) (s : ℝ) : AdaptiveRows (fun x => B (l + s • x)) := by
  have hm : Measurable (fun x : I → ℝ => l + s • x) := by fun_prop
  exact ⟨h.meas.comp hm,fun x y j he =>
    h.past _ _ j (fun k hk => affine_answer _ _ _ _ _ (he k hk))⟩

namespace LinearPolicy

def transcript (d : LinearPolicy I n S) (u : S × (I → ℝ)) := (u.1,d.record u)

theorem transcript_meas (d : LinearPolicy I n S) : Measurable d.transcript :=
  measurable_fst.prodMk d.record_meas

theorem transcript_agree (d : LinearPolicy I n S) (a : S) (x y : I → ℝ)
    (h : SameAnswers (d.realized (a,x)) x y) : d.transcript (a,y) = d.transcript (a,x) := by
  have he : d.realized (a,y) = d.realized (a,x) := (d.adaptive a).agree h
  refine Prod.ext rfl ?_
  change d.record (a,y) = d.record (a,x)
  funext j
  rw [d.record_eq,d.record_eq (a,x),he]
  exact h j

end LinearPolicy

omit [Fintype I] in
def noisyInput (a : T → S) (L : T → I → ℝ) (s : ℝ) (p : T × (I → ℝ)) :=
  (a p.1, L p.1+s • p.2)

omit [Fintype I] in
theorem noisyInput_meas {a : T → S} {L : T → I → ℝ} (ma : Measurable a)
    (ml : Measurable L) (s : ℝ) : Measurable (noisyInput a L s) := by
  unfold noisyInput
  fun_prop

omit [MeasurableSpace T] in
theorem LinearPolicy.noisy_agree (d : LinearPolicy I n S) (a : T → S) (L : T → I → ℝ) (s : ℝ)
    (t : T) (x y : I → ℝ) (h : SameAnswers (d.realized (noisyInput a L s (t,x))) x y) :
    d.transcript (noisyInput a L s (t,y)) = d.transcript (noisyInput a L s (t,x)) :=
  d.transcript_agree _ _ _ (fun j => affine_answer _ _ _ _ _ (h j))

end
end V8.RealModel
