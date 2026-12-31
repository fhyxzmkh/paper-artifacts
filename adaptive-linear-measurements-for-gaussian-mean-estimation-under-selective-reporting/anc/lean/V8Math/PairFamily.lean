import V8Math.RmsBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 300000
namespace V8.RealModel
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {a x : Ω → ℝ}

theorem meas_pairA (ma : Measurable a) (mx : Measurable x) :
    Measurable (fun t => pairA (a t) (x t)) :=
  (moments_pairP.meas.comp mx).sub (ma.mul mx)

theorem meas_pairB (ma : Measurable a) (mx : Measurable x) :
    Measurable (fun t => pairB (a t) (x t)) :=
  ((moments_pairQ.meas.comp mx).add (ma.mul (profileDP.moments.meas.comp mx))).add
    (((ma.pow_const (2:ℕ)).div_const 2).mul (moments_quad.meas.comp mx))

theorem slideTerm_joint (ε : ℝ) : Measurable (fun p : ℝ × (ℝ × ℝ) =>
    slideTerm p.2.1 ε p.1 p.2.2) := by
  have hs := signStep_meas
  have hq := pairQ_cont.measurable
  have hp := pairSlope_cont.measurable
  have hd := pairD2P_cont.measurable
  have hc := pairD3_cont.measurable
  unfold slideTerm pairG pairDQ pairQ' gaussD slideWeight slideArg
  fun_prop

theorem meas_pairE (ε : ℝ) (ma : Measurable a) (mx : Measurable x) :
    Measurable (fun t => pairE (a t) ε (x t)) := by
  have hm : Measurable (fun p : ℝ × Ω => slideTerm (a p.2) ε p.1 (x p.2)) := by
    simpa only [Function.comp_def] using (slideTerm_joint ε).comp
      (show Measurable (fun p : ℝ × Ω => (p.1,a p.2,x p.2)) from
        measurable_fst.prodMk ((ma.comp measurable_snd).prodMk (mx.comp measurable_snd)))
  simpa only [pairE] using (hm.stronglyMeasurable.integral_prod_left' (μ := unitSegment)).measurable

theorem meas_pairD (ε : ℝ) (ma : Measurable a) (mx : Measurable x) :
    Measurable (fun t => pairD (a t) ε (x t)) :=
  (meas_pairB ma mx).add ((meas_pairE ε ma mx).const_mul _)

theorem meas_pairF (ε : ℝ) (ma : Measurable a) (mx : Measurable x) :
    Measurable (fun t => pairF (a t) ε (x t)) :=
  (meas_pairA ma mx).add ((meas_pairD ε ma mx).const_mul _)

theorem meas_cycles {p : Ω → Group3} {g : ℝ → ℝ × ℝ → ℝ} (ma : Measurable a)
    (mp : Measurable p) (hg : Measurable (Function.uncurry g)) :
    Measurable (fun t => cycleSum (g (a t)) (p t)) := by
  have h (q : Ω → Group3) (mq : Measurable q) :
      Measurable (fun t => edge (g (a t)) (q t)) :=
    hg.comp (ma.prodMk (mq.fst.prodMk mq.snd.fst))
  have hc := groupCycle_preserves.measurable
  exact ((h p mp).add (h _ (hc.comp mp))).add (h _ (hc.comp (hc.comp mp)))

theorem meas_groupLead (ε : ℝ) {p : Ω → Group3} (ma : Measurable a) (mp : Measurable p) :
    Measurable (fun t => groupLead (a t) ε (p t)) := by
  apply meas_cycles (g := fun a => edgeThird a ε) ma mp
  exact ((meas_pairE ε measurable_fst measurable_snd.fst).add
    ((meas_pairA measurable_fst measurable_snd.fst).mul
      (meas_pairB measurable_fst measurable_snd.snd))).add
    ((meas_pairB measurable_fst measurable_snd.fst).mul
      (meas_pairA measurable_fst measurable_snd.snd))

theorem meas_groupPairs (ε : ℝ) {p : Ω → Group3} (ma : Measurable a) (mp : Measurable p) :
    Measurable (fun t => groupPairs (a t) ε (p t)) := by
  apply meas_cycles (g := fun a => edgeLast a ε) ma mp
  exact ((((meas_pairA measurable_fst measurable_snd.fst).mul
    (meas_pairE ε measurable_fst measurable_snd.snd)).add
    ((meas_pairE ε measurable_fst measurable_snd.fst).mul
      (meas_pairA measurable_fst measurable_snd.snd))).add
    ((meas_pairD ε measurable_fst measurable_snd.fst).mul
      (meas_pairD ε measurable_fst measurable_snd.snd))).const_mul ε

theorem meas_groupQuad {p : Ω → Group3} (ma : Measurable a) (mp : Measurable p) :
    Measurable (fun t => groupQuad (a t) (p t)) := by
  apply meas_cycles (g := edgeQuad) ma mp
  exact (meas_pairB measurable_fst measurable_snd.fst).add
    ((meas_pairA measurable_fst measurable_snd.fst).mul
      (meas_pairA measurable_fst measurable_snd.snd))

theorem meas_groupRest (ε : ℝ) {p : Ω → Group3} (ma : Measurable a) (mp : Measurable p) :
    Measurable (fun t => groupRest (a t) ε (p t)) :=
  ((meas_groupLead ε ma mp).add (meas_groupPairs ε ma mp)).add
    ((meas_pairF ε ma mp.fst).mul
      ((meas_pairF ε ma mp.snd.fst).mul (meas_pairF ε ma mp.snd.snd)))

end
end V8.RealModel
