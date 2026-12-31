import V8Math.MillComparison
import V8Math.PilotTail
import V8Math.GainUpper

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure MillPilot (n : ℕ) : Prop where
  size : 999700 ≤ n

theorem mill_pilot_size {k N : ℕ} (hN : 1000000 ≤ N) (hk : k ≤ 100) : MillPilot (N-3*k) :=
  ⟨by omega⟩

theorem mill_band : (0.012:ℝ) ∈ Icc (0:ℝ) 1 := by norm_num

variable {n : ℕ} {h : ℝ → ℝ}

theorem MillPilot.npos (hp : MillPilot n) : 0 < (n:ℝ) := by
  exact_mod_cast (show 0 < n by have := hp.size;omega)

theorem MillPilot.scale_pos (hp : MillPilot n) : 0 < pilotScale n 0.012 := by
  have hn := hp.npos
  have hb := biasUnit_pos
  unfold pilotScale;positivity

theorem MillPilot.scale (hp : MillPilot n) : pilotScale n 0.012 < 0.01092 := by
  have h : (999700:ℝ) ≤ n := by exact_mod_cast hp.size
  have h₁ := mul_le_mul h millUnit_sq.1 (by norm_num) (Nat.cast_nonneg n)
  change 1/((n:ℝ)*millUnit^2) < _
  rw [div_lt_iff₀ (by linarith only [h₁])]
  linarith only [h₁]

theorem MillPilot.coeff_scale (hp : MillPilot n) :
    (n:ℝ)*pilotCoeff n 0.012^2 = pilotScale n 0.012 := by
  have h := hp.npos
  unfold pilotCoeff pilotScale
  field_simp

theorem MillPilot.coeff_cancel (hp : MillPilot n) :
    (n:ℝ)*pilotCoeff n 0.012*millUnit = 1 := by
  have h := hp.npos
  have b := biasUnit_pos
  unfold pilotCoeff millUnit
  field_simp

theorem mill_pilot_lp (hh : BandShape h) (n : ℕ) :
    MemLp (pilotZ n 0.012) 2 (pilotLaw n 0.012 h) := by
  let _ := hh.prob mill_band
  exact rowRead_lp (hh.lp mill_band) _

theorem mill_pilot_mean (hp : MillPilot n) (hh : BandShape h) :
    (∫ y, pilotZ n 0.012 y ∂pilotLaw n 0.012 h) = shapeBias h := by
  let _ := hh.prob mill_band
  unfold pilotZ
  rw [rowRead_expectation (hh.lp mill_band),hh.mean mill_band,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,← millUnit,hp.coeff_cancel,one_mul]

theorem mill_pilot_eq (n : ℕ) (y : Fin n → ℝ) :
    pilotZ n 0.012 y = gainPilot n y/millUnit := by
  simp only [pilotZ,rowRead,← Finset.mul_sum,pilotCoeff,gainPilot,millUnit,div_eq_mul_inv,mul_inv]
  ring

end
end V8.RealModel
