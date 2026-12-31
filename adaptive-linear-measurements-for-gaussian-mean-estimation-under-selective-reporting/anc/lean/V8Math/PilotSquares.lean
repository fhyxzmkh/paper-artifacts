import V8Math.PairFamily

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def pilotA (n : ℕ) (ε : ℝ) (y : Fin n → ℝ) := pairC*pilotZ n ε y

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem pilotA_meas (n : ℕ) (ε : ℝ) : Measurable (pilotA n ε) :=
  (pilotZ_meas n ε).const_mul _

theorem PilotBand.small (hp : PilotBand n ε) : ε ∈ Icc (0:ℝ) 0.01 := ⟨hp.pos.le,hp.hi⟩

theorem goodLaw_near (n : ℕ) (ε : ℝ) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    ∀ᵐ y ∂goodLaw n ε h, |pilotZ n ε y-1| ≤ 1.65 :=
  (ae_restrict_mem (pilotGood_meas n ε h)).mono fun _ hy =>
    (pilot_good_range hh hr hy).trans (by norm_num)

theorem pilotB_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms standardG (pairB (pilotA n ε y))) 0.55 := by
  refine RmsBound.of_square (measurable_rms (f := fun y => pairB (pilotA n ε y))
    (meas_pairB ((pilotA_meas _ _).comp measurable_fst) measurable_snd)) ?_ (by norm_num) ?_
  · simp_rw [rms_sq,pairY_eq,pilotA,rowY_eq]
    exact rowY_cover.int hp hh hr
  · simp_rw [rms_sq,pairY_eq]
    exact (table_mean_Y hp hh hr).trans (by norm_num)

theorem pilotA3_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms standardG (pairA (pilotA n ε y))^3) (√0.0041) := by
  have he (a : ℝ) : (rms standardG (pairA a)^3)^2 = pairX a ^ 3 := by
    rw [pairX_square];ring
  have hm := measurable_rms (P := standardG) (f := fun y => pairA (pilotA n ε y))
    (meas_pairA ((pilotA_meas _ _).comp measurable_fst) measurable_snd)
  refine RmsBound.of_square (hm.pow_const (3:ℕ)) ?_ (Real.sqrt_nonneg _) ?_
  · simp_rw [he,pilotA,rowX3_eq]
    exact rowX3_cover.int hp hh hr
  · simp_rw [he,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 0.0041)]
    exact table_mean_X3 hp hh hr

theorem pilotE_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms standardG (pairE (pilotA n ε y) ε)) (√1.38) := by
  let _ := hh.prob hp.unit
  have hm := measurable_rms (P := standardG) (f := fun y => pairE (pilotA n ε y) ε)
    (meas_pairE ε ((pilotA_meas _ _).comp measurable_fst) measurable_snd)
  have hi : Integrable (fun y => pairJGram (pilotA n ε y)) (goodLaw n ε h) := by
    simp_rw [pilotA,rowJ_eq]
    exact rowJ_cover.int hp hh hr
  have hj : Integrable (fun y => 1.047*pairJGram (pilotA n ε y)+1/10^12) (goodLaw n ε h) :=
    (hi.const_mul _).add (integrable_const _)
  refine RmsBound.of_square_upper hm hj ?_ (Real.sqrt_nonneg _) ?_
  · exact (goodLaw_near n ε hh hr).mono fun _ hz => pairE_second_bound (pairC_near hz) hp.small
  · rw [integral_add (hi.const_mul _) (integrable_const _),integral_const_mul,integral_const,
      smul_eq_mul,Real.sq_sqrt (by norm_num)]
    unfold pilotA
    linarith only [table_mean_J hp hh hr,goodLaw_le hp hh]

theorem pilotD_norm (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    RmsBound (goodLaw n ε h) (fun y => rms standardG (pairD (pilotA n ε y) ε)) 0.5618 := by
  have ht := (pilotE_norm hp hh hr).relax (show √(1.38:ℝ) ≤ 1.18 from
    Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩)
  have hi := ((pilotB_norm hp hh hr).add (ht.scale ε hp.pos.le)).relax
    (show 0.55 + ε*1.18 ≤ 0.5618 by linarith only [hp.hi])
  apply hi.shrink (measurable_rms (f := fun y => pairD (pilotA n ε y) ε)
    (meas_pairD ε ((pilotA_meas _ _).comp measurable_fst) measurable_snd))
  filter_upwards [goodLaw_near n ε hh hr] with y hy
  rw [abs_of_nonneg (rms_nonneg _ _)]
  exact pairD_rms (pairC_near hy) hp.small

end
end V8.RealModel
