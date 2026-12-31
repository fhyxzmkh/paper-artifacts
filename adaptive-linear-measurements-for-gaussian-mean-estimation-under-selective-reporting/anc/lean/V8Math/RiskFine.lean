import V8Math.GoodDifference

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem capInfo_pos : 0 < capInfo := lt_trans (by norm_num) capInfo_bounds.1

theorem goodZA_upper (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, pilotZ n ε y*goodA n ε h y ∂goodLaw n ε h) ≤ highZA ε (shapeBias h) := by
  let _ := hh.prob hp.unit
  have hz := pilotZ_good hp hh
  have hd := (diff_rms hp hh).1
  have hs := pilotA_offset hp hh hr
  have h₁ : Integrable (fun y => pilotZ n ε y*signOffsetA n ε y) (goodLaw n ε h) :=
    hz.lp.integrable_mul hs.lp
  have h₂ := (hz.lp.integrable (by norm_num)).const_mul capInfo
  have h₃ : Integrable (fun y => pilotZ n ε y*diffA n ε h y) (goodLaw n ε h) :=
    hz.lp.integrable_mul hd.lp
  have eq (y : Fin n → ℝ) : pilotZ n ε y*goodA n ε h y =
      pilotZ n ε y*signOffsetA n ε y - capInfo*pilotZ n ε y +
      pilotZ n ε y*diffA n ε h y := by
    unfold signOffsetA diffA
    ring
  simp_rw [eq]
  rw [integral_add (f := fun y => pilotZ n ε y*signOffsetA n ε y - capInfo*pilotZ n ε y)
    (h₁.sub h₂) h₃,integral_sub h₁ h₂,integral_const_mul]
  have hv := mul_le_mul_of_nonneg_left (abs_le.mp (pilotGood_mean_error hp hh).le).1 capInfo_pos.le
  have ha : (∫ y, pilotZ n ε y*signOffsetA n ε y ∂goodLaw n ε h) ≤ 0.91*ε^2 :=
    pilotA_cost hp hh hr
  unfold highZA
  linarith only [ha,hv,(le_abs_self _).trans (hz.cross_mean hd)]

theorem goodB_upper (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    (∫ y, goodB n ε h y ∂goodLaw n ε h) ≤ highB ε (shapeBias h) := by
  let _ := hh.prob hp.unit
  have hd := (diff_rms hp hh).2
  have h₁ := (pilotB_offset hp hh hr).lp.integrable (by norm_num)
  have h₂ : Integrable (fun _ => capInfo) (goodLaw n ε h) := integrable_const _
  have h₃ := hd.lp.integrable (by norm_num)
  have eq (y : Fin n → ℝ) : goodB n ε h y =
      signOffsetB n ε y + capInfo + diffB n ε h y := by
    unfold signOffsetB diffB
    ring
  simp_rw [eq]
  rw [integral_add (f := fun y => signOffsetB n ε y + capInfo)
    (h₁.add h₂) h₃,integral_add h₁ h₂,integral_const,smul_eq_mul]
  exact add_le_add (add_le_add (pilotB_cost hp hh hr)
    (mul_le_of_le_one_left capInfo_pos.le (goodLaw_le hp hh)))
    ((le_abs_self _).trans (hd.mass_mean (goodLaw_le hp hh)))

theorem goodRisk_fine (hp : PilotBand n ε) (hh : BandShape h) (hr : 0.97 ≤ shapeBias h) :
    goodRisk n ε h+0.001*ε^4 ≤
      1+pilotScale n ε-1/(n:ℝ)-8*ε^2*capInfo+capSlack n ε+(1-shapeBias h)*capSlope n ε (shapeBias h) :=
  (add_le_add_left (goodRisk_upper hp hh (cap_pilot hp hh) (goodZA_upper hp hh hr)
    (goodB_upper hp hh hr) (goodAA_upper hp hh hr)) _).trans (highRisk_budget hp _)

theorem goodRisk_nonneg_bias (hp : PilotBand n ε) (hh : BandShape h) (hr : 0 ≤ shapeBias h) :
    goodRisk n ε h+0.001*ε^4 ≤ normalizedU n ε := by
  rcases le_total (shapeBias h) 0.97 with hu|hu
  · exact (add_le_add_left (goodRisk_coarse hp hh (by rwa [abs_of_nonneg hr])) _).trans
      (normalized_coarse hp)
  · exact (goodRisk_fine hp hh hu).trans (normalized_fine hp hu (abs_le.mp hh.bias_bound).2)

end
end V8.RealModel
