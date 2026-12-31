import V8Math.PilotSquares

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem pilotQuad_energy (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) :
    (∫ y, rms groupG (groupQuad (pilotA n ε y))^2 ∂goodLaw n ε h) =
    ∫ y, 3*pairY (pilotA n ε y)+3*pairX (pilotA n ε y)^2 ∂goodLaw n ε h := by
  simp_rw [rms_sq,groupQuad_energy]

theorem pilotQuad_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms groupG (groupQuad (pilotA n ε y))) (√0.936) := by
  have hm := measurable_rms (P := groupG) (f := fun y => groupQuad (pilotA n ε y))
    (meas_groupQuad ((pilotA_meas _ _).comp measurable_fst) measurable_snd)
  refine RmsBound.of_square hm ?_ (Real.sqrt_nonneg _) ?_
  · simp_rw [rms_sq,groupQuad_energy,pilotA,rowR_eq]
    exact rowR_cover.int hp hh hr
  · rw [pilotQuad_energy n ε h,Real.sq_sqrt (by norm_num)]
    exact table_mean_R hp hh hr

theorem pilotLead_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms groupG (groupLead (pilotA n ε y) ε))
      (√(3*1.38+6*0.032)) := by
  have hm := measurable_rms (P := groupG) (f := fun y => groupLead (pilotA n ε y) ε)
    (meas_groupLead ε ((pilotA_meas _ _).comp measurable_fst) measurable_snd)
  have hE := pilotE_norm hp hh hr
  have hx : Integrable (fun y => pairX (pilotA n ε y)*pairY (pilotA n ε y)) (goodLaw n ε h) := by
    simp_rw [pilotA,rowXY_eq]
    exact rowXY_cover.int hp hh hr
  have hi : Integrable (fun y => 3*rms standardG (pairE (pilotA n ε y) ε)^2 +
      6*(pairX (pilotA n ε y)*pairY (pilotA n ε y))) (goodLaw n ε h) :=
    (hE.lp.integrable_sq.const_mul _).add (hx.const_mul _)
  refine RmsBound.of_square_upper hm hi ?_ (Real.sqrt_nonneg _) ?_
  · filter_upwards [goodLaw_near n ε hh hr] with y hy
    unfold pilotA
    rw [rms_sq,groupLead_energy (pairC_near hy) hp.small,mul_assoc (6:ℝ)]
  · have he := pow_le_pow_left₀ (rms_nonneg _ _) hE.bound 2
    rw [rms_sq,Real.sq_sqrt (by norm_num)] at he
    rw [integral_add (hE.lp.integrable_sq.const_mul _) (hx.const_mul _),integral_const_mul,
      integral_const_mul,Real.sq_sqrt (by norm_num)]
    exact add_le_add (mul_le_mul_of_nonneg_left he (by norm_num))
      (mul_le_mul_of_nonneg_left (table_mean_XY hp hh hr) (by norm_num))

theorem pilotLast_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms planeG (edgeLast (pilotA n ε y) ε)) 0.0608 := by
  have hE := (pilotE_norm hp hh hr).relax
    (show √(1.38:ℝ) ≤ 1.18 from Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hD := pilotD_norm hp hh hr
  have hb := (((hE.scale (2*1.88) (by norm_num)).add
    (hD.scale 2.914 (by norm_num))).scale 0.01 (by norm_num)).relax
    (show (0.01:ℝ)*(2*1.88*1.18+2.914*0.5618) ≤ 0.0608 by norm_num)
  have hm : Measurable (Function.uncurry (fun y => edgeLast (pilotA n ε y) ε)) := by
    let a := fun p : (Fin n → ℝ) × ℝ × ℝ => pilotA n ε p.1
    have ma : Measurable a := (pilotA_meas _ _).comp measurable_fst
    exact ((((meas_pairA ma measurable_snd.fst).mul (meas_pairE ε ma measurable_snd.snd)).add
      ((meas_pairE ε ma measurable_snd.fst).mul (meas_pairA ma measurable_snd.snd))).add
      ((meas_pairD ε ma measurable_snd.fst).mul (meas_pairD ε ma measurable_snd.snd))).const_mul ε
  apply hb.shrink (measurable_rms hm)
  filter_upwards [goodLaw_near n ε hh hr] with y hy
  rw [abs_of_nonneg (rms_nonneg _ _)]
  exact edge_last_split hy hp.small

end
end V8.RealModel
