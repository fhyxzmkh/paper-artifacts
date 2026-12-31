import V8Math.ReplacePair

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def actualMoment (ε : ℝ) (h : ℝ → ℝ) (t : ℝ) (k : ℕ) :=
  let Q := rawPairLaw (shapeLaw ε h)
  groupMoment Q Q Q t k

def actualA (ε : ℝ) (h : ℝ → ℝ) (z : ℝ) := actualMoment ε h (capBiasUnit*ε*z) 1 / ε
def actualB (ε : ℝ) (h : ℝ → ℝ) (z : ℝ) := actualMoment ε h (capBiasUnit*ε*z) 2

variable {h : ℝ → ℝ} {t ε z : ℝ} {k : ℕ}

theorem replace_group (hh : BandShape h) (he : 0 < ε) (hu : ε ≤ 0.01)
    (ht : |t| ≤ 0.021) (hk : k=1 ∨ k=2) :
    |actualMoment ε h t k-actualMoment ε signStep t k| ≤
      4*reportStep k false ε (shapeBias h)+2*reportStep k true ε (shapeBias h) := by
  have he' : ε ∈ Icc (0:ℝ) 1 := ⟨he.le,hu.trans (by norm_num)⟩
  let _ := hh.prob he'
  let _ := sign_shape.prob he'
  have hw : ε ∈ Icc (0:ℝ) 0.01 := ⟨he.le,hu⟩
  have hp : DensityCeiling (rawPairLaw (shapeLaw ε h)) standardG (1.01^2) :=
    (hh.ceiling hw).raw (hh.ceiling hw)
  have hs : DensityCeiling (rawPairLaw (shapeLaw ε signStep)) standardG (1.01^2) :=
    (sign_shape.ceiling hw).raw (sign_shape.ceiling hw)
  have h1 := replace_pair hh he hu hp hp ht false hk
  have h2 := replace_pair hh he hu hs hp ht false hk
  have h3 := replace_pair hh he hu hs hs ht true hk
  simp only [placedMoment,Bool.false_eq_true,ite_false,ite_true] at h1 h2 h3
  rw [groupMoment_swap (rawPairLaw (shapeLaw ε h)) (rawPairLaw (shapeLaw ε signStep))] at h2
  have h12 := (abs_sub_le _ _ _).trans (add_le_add h1 h2)
  apply ((abs_sub_le _ _ _).trans (add_le_add h12 h3)).trans
  exact le_of_eq (by ring)

theorem shape_shift_small (hz : |z| ≤ 2.6) (he : 0 < ε) (hu : ε ≤ 0.01) :
    |capBiasUnit*ε*z| ≤ 0.021 := by
  rw [abs_mul,abs_mul,abs_of_pos biasUnit_pos,abs_of_pos he]
  exact (mul_le_mul (mul_le_mul biasUnit_upper hu he.le (by norm_num))
    hz (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem replace_first (hh : BandShape h) (he : 0 < ε) (hu : ε ≤ 0.01) (hz : |z| ≤ 2.6) :
    |actualA ε h z-actualA ε signStep z| ≤ 7*(1-shapeBias h) := by
  have hd := sub_nonneg.mpr (abs_le.mp hh.bias_bound).2
  have hb := (mul_le_mul firstRate_sum.le biasUnit_upper biasUnit_pos.le (by norm_num)).trans
    (by norm_num : (8.4:ℝ)*0.798 ≤ 7)
  rw [actualA,actualA,← sub_div,abs_div,abs_of_pos he,div_le_iff₀ he]
  apply (replace_group hh he hu (shape_shift_small hz he hu) (k := 1) (Or.inl rfl)).trans
  simp only [reportStep,ite_true,stepCost,zero_mul,add_zero]
  linarith only [mul_le_mul_of_nonneg_right hb (mul_nonneg hd he.le)]

theorem replace_second (hh : BandShape h) (he : 0 < ε) (hu : ε ≤ 0.01) (hz : |z| ≤ 2.6) :
    |actualB ε h z-actualB ε signStep z| ≤ 3.5*(1-shapeBias h)+116*ε^5 := by
  have hd := sub_nonneg.mpr (abs_le.mp hh.bias_bound).2
  have hb : (6*(6.4*ε+0.64))*capBiasUnit ≤ 3.5 :=
    (mul_le_mul (show 6*(6.4*ε+0.64) ≤ 6*(6.4*0.01+0.64) by linarith only [hu])
      biasUnit_upper biasUnit_pos.le (by norm_num)).trans (by norm_num)
  apply (replace_group hh he hu (shape_shift_small hz he hu) (k := 2) (Or.inr rfl)).trans
  have hs (last : Bool) : reportStep 2 last ε (shapeBias h) =
      (6.4*ε+0.64)*capBiasUnit*(1-shapeBias h)+19.2*ε^5 := by
    rw [reportStep,ite_eq_right (by norm_num : (2:ℕ) ≠ 1),stepCost]
    field_simp
    ring
  rw [hs,hs]
  linarith only [mul_le_mul_of_nonneg_right hb hd,pow_pos he 5]

theorem cap_replace (hh : BandShape h) (he : 0 < ε) (hu : ε ≤ 0.01)
    (hz : |z-shapeBias h| ≤ 1.6) :
    |actualA ε h z-actualA ε signStep z| ≤ 7*(1-shapeBias h) ∧
    |actualB ε h z-actualB ε signStep z| ≤ 3.5*(1-shapeBias h)+116*ε^5 := by
  have hv : |z| ≤ 2.6 := by
    have h1 := abs_sub_le z (shapeBias h) 0
    simp only [sub_zero] at h1
    linarith only [h1,hz,hh.bias_bound]
  exact ⟨replace_first hh he hu hv,replace_second hh he hu hv⟩

end
end V8.RealModel
