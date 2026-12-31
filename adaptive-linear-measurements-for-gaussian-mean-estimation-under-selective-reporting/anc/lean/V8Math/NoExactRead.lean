import V8Math.AdaptivePosterior
import V8Math.BandEquivalence

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K : Type} [Fintype I] [Fintype K] {n : ℕ}

theorem redraw_coordinate_law {B : Fin n → I → ℝ} {C : K → I → ℝ}
    (he : SameRowSpace B C) (ho : OrthoRows C) {i : I} (hi : leverage C i < 1) (x : I → ℝ) :
    MeasurePreserving (fun y => redraw B x y i) (gaussianRows I)
      (standardG.map (fun z => rowRead (rowMix C (readColumn C i)) x+leftoverSd C i*z)) := by
  have hp := unit_axis_preserving (residualRow_norm ho hi)
  have hv := leftoverSd_pos hi
  let m := rowRead (rowMix C (readColumn C i)) x
  let f := fun z => m+leftoverSd C i*z
  have hm : Measurable f := by unfold f;fun_prop
  have h : (fun y => redraw B x y i) = f ∘ (rowRead (residualRow C i)) := by
    funext y
    rw [redraw_coordinate he ho,Function.comp_apply,residualRow,rowRead_scale]
    unfold f m
    rw [← mul_assoc,mul_inv_cancel₀ hv.ne',one_mul]
  rw [h]
  exact (MeasurePreserving.mk hm rfl).comp hp

theorem redraw_avoids {B : Fin n → I → ℝ} (hc : HalfCap B) (i : I) (x : I → ℝ) (c : ℝ) :
    ∀ᵐ y ∂gaussianRows I, redraw B x y i ≠ c := by
  obtain ⟨k,_,C,ho,he⟩ := exists_ortho_rows B
  have hi := (halfCap_iff_leverage ho).mp ((halfCap_congr he).mp hc) i
  have hv := hi.trans_lt (by norm_num : (1:ℝ)/2 < 1)
  have hs := leftoverSd_pos hv
  let m := rowRead (rowMix C (readColumn C i)) x
  have hp := redraw_coordinate_law he ho hv x
  apply hp.quasiMeasurePreserving.ae (p := fun y => y ≠ c)
  have hm : Measurable (fun z => m+leftoverSd C i*z) := by fun_prop
  apply (ae_map_iff hm.aemeasurable (measurableSet_singleton c).compl).mpr
  filter_upwards [normal_avoid ((c-m)/leftoverSd C i)] with z hz
  change m+leftoverSd C i*z ≠ c
  intro h
  apply hz
  rw [eq_div_iff hs.ne']
  linarith only [h]

theorem no_exact_standard {B : (I → ℝ) → Fin n → I → ℝ} (h : AdaptiveRows B)
    (hc : ∀ x, HalfCap (B x)) {d : (Fin n → ℝ) → ℝ} (hd : Measurable d) (i : I) :
    ∀ᵐ x ∂gaussianRows I, x i ≠ d (recordAnswers B x) := by
  have hp := adaptive_refresh h
  have he : MeasurableSet {x | x i ≠ d (recordAnswers B x)} :=
    (measurableSet_eq_fun (measurable_pi_apply i) (hd.comp h.record_meas)).compl
  have hv : ∀ᵐ x ∂((gaussianRows I).prod (gaussianRows I)).map (refreshPath B),
      x i ≠ d (recordAnswers B x) := by
    apply (ae_map_iff hp.aemeasurable he).mpr
    apply (Measure.ae_prod_iff_ae_ae (hp.measurable he)).mpr
    refine ae_of_all _ fun x => ?_
    change ∀ᵐ y ∂gaussianRows I, refreshPath B (x,y) i ≠ d (recordAnswers B (refreshPath B (x,y)))
    simp only [h.record_refresh]
    exact redraw_avoids (hc x) i x _
  rwa [hp.map_eq] at hv

end
end V8.RealModel
