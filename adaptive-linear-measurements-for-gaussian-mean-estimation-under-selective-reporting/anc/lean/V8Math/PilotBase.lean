import V8Math.ShapeDelta
import V8Math.ShapeTilt
import V8Math.SampleMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure PilotBand (n : ℕ) (ε : ℝ) : Prop where
  lo : 0.001 ≤ ε
  hi : ε ≤ 0.01
  size : 100 ≤ (n+48:ℝ)*ε^2

def pilotScale (n : ℕ) (ε : ℝ) := 1/((n:ℝ)*(capBiasUnit*ε)^2)
def pilotVar (n : ℕ) (ε : ℝ) := 1.021*pilotScale n ε
def pilotCoeff (n : ℕ) (ε : ℝ) := 1/((n:ℝ)*(capBiasUnit*ε))
def pilotZ (n : ℕ) (ε : ℝ) := rowRead (fun _ : Fin n => pilotCoeff n ε)
abbrev pilotLaw (n : ℕ) (ε : ℝ) (h : ℝ → ℝ) :=
  Measure.pi (fun _ : Fin n => shapeLaw ε h)

variable {n : ℕ} {ε : ℝ} {h : ℝ → ℝ}

theorem PilotBand.pos (hp : PilotBand n ε) : 0 < ε := lt_of_lt_of_le (by norm_num) hp.lo

theorem PilotBand.unit (hp : PilotBand n ε) : ε ∈ Icc (0:ℝ) 1 :=
  ⟨hp.pos.le,hp.hi.trans (by norm_num)⟩

theorem PilotBand.nscale (hp : PilotBand n ε) : 99.9952 ≤ (n:ℝ)*ε^2 := by
  have h := pow_le_pow_left₀ hp.pos.le hp.hi 2
  linarith only [h,hp.size]

theorem PilotBand.nmin (hp : PilotBand n ε) : 999952 ≤ (n:ℝ) := by
  have h := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hp.pos.le hp.hi 2)
    (Nat.cast_nonneg (α := ℝ) n)
  linarith only [h,hp.nscale]

theorem PilotBand.npos (hp : PilotBand n ε) : 0 < (n:ℝ) :=
  lt_of_lt_of_le (by norm_num) hp.nmin

theorem PilotBand.scale_pos (hp : PilotBand n ε) : 0 < pilotScale n ε := by
  have h := hp.npos
  have k := hp.pos
  have b := biasUnit_pos
  unfold pilotScale
  positivity

theorem PilotBand.scale_bound (hp : PilotBand n ε) : pilotScale n ε < 0.01571 := by
  have h := hp.npos
  have k := hp.pos
  have b := biasUnit_pos
  rw [pilotScale,div_lt_iff₀ (by positivity)]
  have hh := mul_le_mul hp.nscale biasUnit_bounds.1 (by norm_num)
    (by positivity : 0 ≤ (n:ℝ)*ε^2)
  linarith only [hh]

theorem PilotBand.var_pos (hp : PilotBand n ε) : 0 < pilotVar n ε :=
  mul_pos (by norm_num) hp.scale_pos

theorem PilotBand.var_bound (hp : PilotBand n ε) : pilotVar n ε < 0.01604 := by
  unfold pilotVar
  linarith only [hp.scale_bound]

theorem PilotBand.coeff_scale (hp : PilotBand n ε) :
    (n:ℝ)*pilotCoeff n ε^2 = pilotScale n ε := by
  have h := hp.npos
  unfold pilotCoeff pilotScale
  field_simp

theorem PilotBand.coeff_cancel (hp : PilotBand n ε) :
    (n:ℝ)*pilotCoeff n ε*(capBiasUnit*ε) = 1 := by
  have h := hp.npos
  have k := hp.pos
  have b := biasUnit_pos
  unfold pilotCoeff
  field_simp

theorem pilotZ_meas (n : ℕ) (ε : ℝ) : Measurable (pilotZ n ε) := by
  unfold pilotZ rowRead
  fun_prop

theorem pilotZ_lp (hp : PilotBand n ε) (hh : BandShape h) :
    MemLp (pilotZ n ε) 2 (pilotLaw n ε h) := by
  let _ := hh.prob hp.unit
  exact rowRead_lp (hh.lp hp.unit) _

theorem pilotZ_mean (hp : PilotBand n ε) (hh : BandShape h) :
    (∫ y, pilotZ n ε y ∂pilotLaw n ε h) = shapeBias h := by
  let _ := hh.prob hp.unit
  unfold pilotZ
  rw [rowRead_expectation (hh.lp hp.unit),hh.mean hp.unit,
    Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← mul_assoc,hp.coeff_cancel,one_mul]

end
end V8.RealModel
