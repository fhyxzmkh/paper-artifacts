import V8Math.GainBand

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {h : ℝ → ℝ} {ε : ℝ}

def gainAt (t : ℝ) (p : Group3) := gainT (translateTriple (-t) p)
def singleAt (t x : ℝ) := rawSignScore (x-t)

def gainFirst (ε : ℝ) (h : ℝ → ℝ) (t : ℝ) := ∫ p, gainAt t p ∂gainLaw ε h
def gainSecond (ε : ℝ) (h : ℝ → ℝ) (t : ℝ) := ∫ p, gainAt t p^2 ∂gainLaw ε h
def singleFirst (ε : ℝ) (h : ℝ → ℝ) (t : ℝ) := ∫ x, singleAt t x ∂shapeLaw ε h
def singleSecond (ε : ℝ) (h : ℝ → ℝ) (t : ℝ) := ∫ x, singleAt t x^2 ∂shapeLaw ε h

theorem gainAt_joint : Measurable (Function.uncurry gainAt) :=
  gainT_meas.comp (show Measurable (fun p : ℝ × Group3 => translateTriple (-p.1) p.2) by
    unfold translateTriple;fun_prop)

theorem singleAt_joint : Measurable (Function.uncurry singleAt) :=
  rawSignScore_meas.comp (measurable_snd.sub measurable_fst)

theorem gainAt_meas (t : ℝ) : Measurable (gainAt t) := gainT_meas.comp (translateTriple_meas _)

theorem singleAt_meas (t : ℝ) : Measurable (singleAt t) :=
  rawSignScore_meas.comp (measurable_id'.sub_const t)

theorem BandShape.exact_ceiling (hh : BandShape h) (he : 0 ≤ ε) :
    DensityCeiling (shapeLaw ε h) standardG (1+ε) := by
  refine ⟨by positivity,?_⟩
  rw [shapeLaw,← withDensity_const]
  apply withDensity_mono
  exact ae_of_all _ fun x => ENNReal.ofReal_le_ofReal (hh.range he x).2

theorem gain_ceiling (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    DensityCeiling (gainLaw ε h) groupG ((1+ε)^3) := by
  let _ := hh.prob he
  have hc := hh.exact_ceiling he.1
  rw [show (1+ε)^3=(1+ε)*((1+ε)*(1+ε)) by ring]
  exact hc.prod (hc.prod hc)

theorem gainAt_lp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    MemLp (gainAt t) 2 (gainLaw ε h) :=
  (memLp_two_iff_integrable_sq (gainAt_meas _).aestronglyMeasurable).mpr
    ((gain_ceiling hh he).int (gain_shift_lp (-t)).integrable_sq)

theorem singleAt_lp (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    MemLp (singleAt t) 2 (shapeLaw ε h) := by
  apply (memLp_two_iff_integrable_sq (singleAt_meas _).aestronglyMeasurable).mpr
  simp only [singleAt,sub_eq_add_neg]
  exact (hh.exact_ceiling he.1).int (gain_single_lp (-t)).integrable_sq

theorem gainSecond_le (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (t : ℝ) :
    gainSecond ε h t ≤ (1+ε)^3*(gainInfo+100*t^2) := by
  have h' := (gain_group_gaussian (-t)).2
  rw [neg_sq] at h'
  exact ((gain_ceiling hh he).integral (gain_shift_lp (-t)).integrable_sq
    (fun _ => sq_nonneg _)).trans (mul_le_mul_of_nonneg_left h' (gain_ceiling hh he).pos)

theorem singleSecond_le (hh : BandShape h) (he : 0 ≤ ε) (t : ℝ) :
    singleSecond ε h t ≤ (1+ε)^3*(signVariance+100*t^2) := by
  have h' := (gain_single_gaussian (-t)).2
  rw [neg_sq] at h'
  have hb : 1+ε ≤ (1+ε)^3 := by nlinarith [sq_nonneg ε,show 0 ≤ ε^3 by positivity]
  unfold singleSecond singleAt
  simp only [sub_eq_add_neg]
  exact ((hh.exact_ceiling he).integral (gain_single_lp (-t)).integrable_sq
    (fun _ => sq_nonneg _)).trans (mul_le_mul hb h' (integral_nonneg fun _ => sq_nonneg _)
    (by positivity))

end
end V8.RealModel
