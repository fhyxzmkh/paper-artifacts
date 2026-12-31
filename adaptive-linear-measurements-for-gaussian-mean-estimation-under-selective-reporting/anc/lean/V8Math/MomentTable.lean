import V8Math.ProductRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem table_sup_X {z : ℝ} (hz : |z-1| ≤ 1.65) :
    |pairX (pairC*z)| ≤ 3.53 := by
  rw [rowX_eq]
  exact (rowX_cover.sup hz).trans (by norm_num [PilotPoly.eval,upperX])

theorem table_sup_Y {z : ℝ} (hz : |z-1| ≤ 1.65) :
    |pairY (pairC*z)| ≤ 8.08 := by
  rw [rowY_eq]
  exact (rowY_cover.sup hz).trans (by norm_num [PilotPoly.eval,upperY])

theorem table_sup_J {z : ℝ} (hz : |z-1| ≤ 1.65) :
    |pairJGram (pairC*z)| ≤ 38.30 := by
  rw [rowJ_eq]
  exact (rowJ_cover.sup hz).trans (by norm_num [PilotPoly.eval,upperJ])

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem table_mean_X (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, pairX (pairC*pilotZ n ε y) ∂goodLaw n ε h) ≤ 0.082 := by
  simp_rw [rowX_eq]
  exact (rowX_cover.average hp hh hr).trans (by norm_num [PilotPoly.budget,upperX])

theorem table_mean_Y (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, pairY (pairC*pilotZ n ε y) ∂goodLaw n ε h) ≤ 0.301 := by
  simp_rw [rowY_eq]
  exact (rowY_cover.average hp hh hr).trans (by norm_num [PilotPoly.budget,upperY])

theorem table_mean_J (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, pairJGram (pairC*pilotZ n ε y) ∂goodLaw n ε h) ≤ 1.31 := by
  simp_rw [rowJ_eq]
  exact (rowJ_cover.average hp hh hr).trans (by norm_num [PilotPoly.budget,upperJ])

theorem table_mean_XY (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, pairX (pairC*pilotZ n ε y)*pairY (pairC*pilotZ n ε y) ∂goodLaw n ε h) ≤ 0.032 := by
  simp_rw [rowXY_eq]
  exact (rowXY_cover.average hp hh hr).trans (by norm_num [PilotPoly.budget,upperXY])

theorem table_mean_Q (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, 2*pairY (pairC*pilotZ n ε y)+pairX (pairC*pilotZ n ε y)^2 ∂goodLaw n ε h) ≤ 0.612 := by
  simp_rw [rowQ_eq]
  exact (rowQ_cover.average hp hh hr).trans (by norm_num [PilotPoly.budget,upperQ])

theorem table_mean_R (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, 3*pairY (pairC*pilotZ n ε y)+3*pairX (pairC*pilotZ n ε y)^2 ∂goodLaw n ε h) ≤ 0.936 := by
  simp_rw [rowR_eq]
  exact (rowR_cover.average hp hh hr).trans (by norm_num [PilotPoly.budget,upperR])

theorem table_mean_X3 (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, pairX (pairC*pilotZ n ε y)^3 ∂goodLaw n ε h) ≤ 0.0041 := by
  simp_rw [rowX3_eq]
  exact (rowX3_cover.average hp hh hr).trans (by norm_num [PilotPoly.budget,upperX3])

end
end V8.RealModel
