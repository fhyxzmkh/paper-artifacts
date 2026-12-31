import V8Math.BitBaseline

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Pointwise
namespace Encoder

theorem base_layer (f : Encoder) {b x : ℝ} (hb : 0 < b) (hf : f.meanBit x < b/4)
    (z : ℝ) :
    min (f.chance (gaussianReal x 1) z) (1-f.chance (gaussianReal x 1) z) =
      min ((f.base b).chance (gaussianReal x 1) z) (1-(f.base b).chance (gaussianReal x 1) z) +
      (f.chance (gaussianReal x 1) z-(f.base b).chance (gaussianReal x 1) z) := by
  rcases lt_or_ge (coin z) b with h|h
  · have he : (f.base b).level z = f.level z := by
      ext y
      simp [level,base,max_eq_right hb.le,h]
    simp [chance,he]
  · have he : (f.base b).level z = ∅ := by
      apply eq_empty_iff_forall_notMem.mpr
      exact fun y => not_lt_of_ge ((f.base_le hb.le y).trans h)
    have ht := f.chance_small hb hf h
    have hc : f.chance (gaussianReal x 1) z < 1/2 :=
      lt_of_le_of_lt (measureReal_mono (fun y ha => show coin z ≤ f.f y from le_of_lt ha)) ht
    have hz : (f.base b).chance (gaussianReal x 1) z = 0 := by simp [chance,he]
    rw [hz,min_eq_left (by linarith)]
    norm_num

theorem spread_base (f : Encoder) {b x : ℝ} (hb : 0 < b) (hf : f.meanBit x < b/4) :
    f.spread x = (f.base b).spread x+(f.excess b).meanBit x := by
  let P := gaussianReal x 1
  obtain ⟨i₁,e₁⟩ := f.chance_integral P
  obtain ⟨i₂,e₂⟩ := (f.base b).chance_integral P
  obtain ⟨i₃,e₃⟩ := (f.base b).deviation_layer P
  have h := (f.deviation_layer (gaussianReal x 1)).2
  simp_rw [f.base_layer hb hf] at h
  have hi : Integrable (fun z => f.chance P z-(f.base b).chance P z) uniformCoin :=
    i₁.sub i₂
  unfold P at *
  rw [integral_add i₃ hi,integral_sub i₁ i₂,e₁,e₂,e₃] at h
  rw [mean_excess]
  exact h.symm

theorem split_endpoints (f : Encoder) {b x : ℝ} (hb : 0 < b) (hf : f.meanBit x < b/4) :
    f.lower x = (f.base b).lower x+(f.excess b).meanBit x/2 ∧
    f.upper x = (f.base b).upper x+1.5*(f.excess b).meanBit x := by
  unfold lower upper
  rw [f.spread_base hb hf]
  constructor <;> linarith [mean_excess f b x]

theorem minkowski (f : Encoder) {b x : ℝ} (hb : 0 < b) (hf : f.meanBit x < b/4) :
    bitRange x (1/2) f.f = bitRange x (1/2) (f.base b).f +
      Icc ((f.excess b).meanBit x/2) (1.5*(f.excess b).meanBit x) := by
  obtain ⟨hl,hu⟩ := f.split_endpoints hb hf
  rw [half_interval,half_interval,Icc_add_Icc ((f.base b).ordered x)
    (by linarith [f.excess_nonneg b x]),hl,hu]

end Encoder

end
end V8.RealModel
