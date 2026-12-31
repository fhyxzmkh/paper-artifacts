import V8Math.MillJump

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millSlice (t x : ℝ) (p : ℝ × ℝ) := millAt t (x,p.1,p.2)
def spareSlice (t v : ℝ) (p : ℝ × ℝ) := millAt t (p.1,p.2,v)

theorem millSlice_meas (t x : ℝ) : Measurable (millSlice t x) :=
  (millAt_meas t).comp (measurable_const.prodMk measurable_id')

theorem spareSlice_meas (t v : ℝ) : Measurable (spareSlice t v) :=
  (millAt_meas t).comp (measurable_fst.prodMk (measurable_snd.prodMk measurable_const))

variable {P Q R : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q] [IsProbabilityMeasure R]

theorem mill_group_lp (hp : MillLaw P) (hq : MillLaw Q) (hr : MillLaw R) (t : ℝ) :
    MemLp (millAt t) 2 (groupLaw P Q R) :=
  millRule_lp t ((hp.lp standardG_memLp).comp_measurePreserving measurePreserving_fst)
    ((hq.lp standardG_memLp).comp_measurePreserving (measurePreserving_fst.comp measurePreserving_snd))
    ((hr.lp standardG_memLp).comp_measurePreserving (measurePreserving_snd.comp measurePreserving_snd))

theorem millSlice_lp (hq : MillLaw Q) (hr : MillLaw R) (t x : ℝ) :
    MemLp (millSlice t x) 2 (Q.prod R) := by
  let f := fun p : ℝ × ℝ => (x,p.1,p.2)
  have mf : Measurable f := measurable_const.prodMk measurable_id'
  let _ := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable (μ := Q.prod R)).mpr inferInstance
  have hm : MeasurePreserving f (Q.prod R) ((Q.prod R).map f) := ⟨mf,rfl⟩
  have ht : MemLp (millAt t) 2 ((Q.prod R).map f) := by
    apply millRule_lp
    · exact (memLp_map_measure_iff measurable_fst.aestronglyMeasurable
        mf.aemeasurable).mpr (memLp_const x)
    · exact (memLp_map_measure_iff measurable_snd.fst.aestronglyMeasurable mf.aemeasurable).mpr
        ((hq.lp standardG_memLp).comp_measurePreserving measurePreserving_fst)
    · exact (memLp_map_measure_iff measurable_snd.snd.aestronglyMeasurable mf.aemeasurable).mpr
        ((hr.lp standardG_memLp).comp_measurePreserving measurePreserving_snd)
  exact ht.comp_measurePreserving hm

theorem spareSlice_lp (hp : MillLaw P) (hq : MillLaw Q) (t v : ℝ) :
    MemLp (spareSlice t v) 2 (P.prod Q) := by
  let f := fun p : ℝ × ℝ => (p.1,p.2,v)
  have mf : Measurable f := measurable_fst.prodMk (measurable_snd.prodMk measurable_const)
  let _ := (Measure.isProbabilityMeasure_map_iff mf.aemeasurable (μ := P.prod Q)).mpr inferInstance
  have hm : MeasurePreserving f (P.prod Q) ((P.prod Q).map f) := ⟨mf,rfl⟩
  have ht : MemLp (millAt t) 2 ((P.prod Q).map f) := by
    apply millRule_lp
    · exact (memLp_map_measure_iff measurable_fst.aestronglyMeasurable mf.aemeasurable).mpr
        ((hp.lp standardG_memLp).comp_measurePreserving measurePreserving_fst)
    · exact (memLp_map_measure_iff measurable_snd.fst.aestronglyMeasurable mf.aemeasurable).mpr
        ((hq.lp standardG_memLp).comp_measurePreserving measurePreserving_snd)
    · exact (memLp_map_measure_iff measurable_snd.snd.aestronglyMeasurable
        mf.aemeasurable).mpr (memLp_const v)
  exact ht.comp_measurePreserving hm

end
end V8.RealModel
