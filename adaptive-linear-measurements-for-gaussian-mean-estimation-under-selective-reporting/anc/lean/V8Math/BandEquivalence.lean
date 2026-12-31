import V8Math.IndependentSum
import V8Math.SignalDensity

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem copies_ac {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (h : P ≪ Q) (n : ℕ) : copies P n ≪ copies Q n := by
  induction n with
  | zero =>
    have he : copies P 0 = copies Q 0 := by
      apply Measure.pi_eq
      intro s _
      rw [copies,Measure.pi_pi]
      simp
    rw [he]
  | succ n ih =>
    have hp := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => P) 0).symm
    have hq := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => Q) 0).symm
    have he : (P.prod (copies P n)) ≪ Q.prod (copies Q n) := h.prod ih
    unfold copies
    rw [← hp.map_eq,← hq.map_eq]
    exact he.map hp.measurable

variable {μ ε : ℝ} {P : Measure ℝ}

theorem InBand.ac_standard (h : InBand μ ε P) : P ≪ standardG := by
  obtain ⟨_,w,_,_,rfl⟩ := h
  refine (withDensity_absolutelyContinuous _ _).trans ?_
  rw [gaussian_shift_density]
  exact withDensity_absolutelyContinuous _ _

theorem InBand.standard_ac (h : InBand μ ε P) (he : ε < 1) : standardG ≪ P := by
  obtain ⟨_,w,mw,hw,rfl⟩ := h
  have ht : standardG ≪ gaussianReal μ 1 := by
    rw [gaussian_shift_density]
    apply withDensity_absolutelyContinuous' (shiftLikelihood_meas _).ennreal_ofReal.aemeasurable
    exact ae_of_all _ fun _ => (ENNReal.ofReal_pos.mpr (Real.exp_pos _)).ne'
  apply ht.trans
  apply withDensity_absolutelyContinuous' mw.ennreal_ofReal.aemeasurable
  filter_upwards [hw] with y hy
  exact (ENNReal.ofReal_pos.mpr ((sub_pos.mpr he).trans_le hy.1)).ne'

theorem InBand.samples_equiv (h : InBand μ ε P) (he : ε < 1) (n : ℕ) :
    copies P n ≪ gaussianRows (Fin n) ∧ gaussianRows (Fin n) ≪ copies P n := by
  let _ := h.1
  exact ⟨copies_ac h.ac_standard n,copies_ac (h.standard_ac he) n⟩

end
end V8.RealModel
