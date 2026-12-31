import V8Math.PilotBase
import V8Math.RotatedScore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure DensityCeiling {Ω : Type} [MeasurableSpace Ω] (P Q : Measure Ω) (c : ℝ) : Prop where
  pos : 0 ≤ c
  le : P ≤ ENNReal.ofReal c • Q

variable {Ω X : Type} [MeasurableSpace Ω] [MeasurableSpace X]
  {P Q : Measure Ω} {R S : Measure X} {c d : ℝ}

theorem DensityCeiling.prod [SFinite S] (hp : DensityCeiling P Q c) (hr : DensityCeiling R S d) :
    DensityCeiling (P.prod R) (Q.prod S) (c*d) := by
  refine ⟨mul_nonneg hp.pos hr.pos,?_⟩
  have h := Measure.prod_mono hp.le hr.le
  rwa [Measure.prod_smul_left,Measure.prod_smul_right,smul_smul,← ENNReal.ofReal_mul hp.pos] at h

theorem DensityCeiling.map {f : Ω → X} (hp : DensityCeiling P Q c)
    (hf : MeasurePreserving f Q S) : DensityCeiling (P.map f) S c := by
  have h := Measure.map_mono hp.le hf.measurable
  rw [Measure.map_smul _ hf.aemeasurable,hf.map_eq] at h
  exact ⟨hp.pos,h⟩

theorem DensityCeiling.int (hp : DensityCeiling P Q c) {f : Ω → ℝ} (hf : Integrable f Q) :
    Integrable f P :=
  (hf.smul_measure ENNReal.ofReal_ne_top).mono_measure hp.le

theorem DensityCeiling.lp (hp : DensityCeiling P Q c) {f : Ω → ℝ} (hf : MemLp f 2 Q) :
    MemLp f 2 P := by
  have hac : P ≪ Q := Measure.absolutelyContinuous_of_le_smul hp.le
  exact (memLp_two_iff_integrable_sq (hf.aestronglyMeasurable.mono_ac hac)).mpr
    (hp.int hf.integrable_sq)

theorem DensityCeiling.integral (hp : DensityCeiling P Q c) {f : Ω → ℝ}
    (hi : Integrable f Q) (hn : ∀ x, 0 ≤ f x) :
    (∫ x, f x ∂P) ≤ c * ∫ x, f x ∂Q := by
  have h := integral_mono_measure hp.le (ae_of_all _ hn) (hi.smul_measure ENNReal.ofReal_ne_top)
  rwa [integral_smul_measure,ENNReal.toReal_ofReal hp.pos,smul_eq_mul] at h

theorem DensityCeiling.event [IsFiniteMeasure Q] (hp : DensityCeiling P Q c)
    (s : Set Ω) : P.real s ≤ c*Q.real s := by
  have h := hp.le s
  rw [smul_apply,smul_eq_mul] at h
  have hh := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top (measure_ne_top _ s)) h
  rwa [ENNReal.toReal_mul,ENNReal.toReal_ofReal hp.pos] at hh

def rawPair (p : ℝ × ℝ) := (p.1+p.2)/√2
def mixPairLaw (P Q : Measure ℝ) := (P.prod Q).map rawPair
def rawPairLaw (P : Measure ℝ) := mixPairLaw P P

theorem rawPair_preserving : MeasurePreserving rawPair planeG standardG := by
  have he : rawPair = planeMix halfNoise halfNoise := by
    funext p;rw [rawPair,planeMix,halfNoise_eq_div];ring
  rw [he]
  exact planeMix_preserving halfNoise_rotation

theorem rawPair_meas : Measurable rawPair := rawPair_preserving.measurable

instance mixPair_prob {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    IsProbabilityMeasure (mixPairLaw P Q) :=
  (Measure.isProbabilityMeasure_map_iff rawPair_meas.aemeasurable).mpr inferInstance

instance rawPair_prob {P : Measure ℝ} [IsProbabilityMeasure P] :
    IsProbabilityMeasure (rawPairLaw P) := mixPair_prob

theorem rawPair_swap (P Q : Measure ℝ) [IsProbabilityMeasure P] [IsProbabilityMeasure Q] :
    mixPairLaw P Q = mixPairLaw Q P := by
  have he : rawPair ∘ Prod.swap = rawPair := by funext p;simp [rawPair,add_comm]
  unfold mixPairLaw
  rw [← Measure.prod_swap (μ := P) (ν := Q),Measure.map_map rawPair_meas measurable_swap,he]

theorem BandShape.ceiling {ε : ℝ} {h : ℝ → ℝ} (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 0.01) :
    DensityCeiling (shapeLaw ε h) standardG 1.01 := by
  refine ⟨by norm_num,?_⟩
  rw [shapeLaw,← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal ((hh.range he.1 x).2.trans
    (by linarith only [he.2]))

theorem DensityCeiling.raw {P Q : Measure ℝ} (hp : DensityCeiling P standardG 1.01)
    (hq : DensityCeiling Q standardG 1.01) :
    DensityCeiling (mixPairLaw P Q) standardG (1.01^2) := by
  rw [sq]
  exact (hp.prod hq).map rawPair_preserving

end
end V8.RealModel
