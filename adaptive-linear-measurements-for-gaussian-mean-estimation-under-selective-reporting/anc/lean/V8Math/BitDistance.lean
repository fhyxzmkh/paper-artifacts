import V8Math.RootMaximum
import V8Math.BandEquivalence

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem bitDistance_upper {p q : ℝ} (hp : 0 ≤ p) (h : p ≤ q) (hq : q < 1) :
    bitDistance p q ≤ (√q-√p)^2/(1-q) := by
  have hu := hp.trans h
  have ha := sub_pos.mpr hq
  have hb := sub_nonneg.mpr (h.trans hq.le)
  have hs : (√(1-p)-√(1-q))*√(1-q) ≤ (√q-√p)*√q := by
    nlinarith only [sq_nonneg (√(1-p)-√(1-q)),sq_nonneg (√q-√p),Real.sq_sqrt hp,
      Real.sq_sqrt hu,Real.sq_sqrt hb,Real.sq_sqrt ha.le]
  have hl := mul_nonneg (sub_nonneg.mpr (Real.sqrt_le_sqrt (sub_le_sub (le_refl (1:ℝ)) h)))
    (Real.sqrt_nonneg (1-q))
  have hh := pow_le_pow_left₀ hl hs 2
  rw [mul_pow,mul_pow,Real.sq_sqrt ha.le,Real.sq_sqrt hu] at hh
  rw [bitDistance,le_div_iff₀ ha]
  linarith

theorem bit_pair_positive {x y p q : ℝ} {f : Encoder}
    (hp : p ∈ bitRange x (1/2) f.f) (hq : q ∈ bitRange y (1/2) f.f) (h : p < q) :
    0 < p := by
  obtain ⟨P,hP,rfl⟩ := hp
  obtain ⟨Q,hQ,rfl⟩ := hq
  let _ := hP.1
  let _ := hQ.1
  have hac : Q ≪ P := hQ.ac_standard.trans (hP.standard_ac (by norm_num))
  rcases (f.mean_range P).1.eq_or_lt with he|he
  · have hh := (integral_eq_zero_iff_of_nonneg (fun x => (f.valid x).1)
      (f.integrable P)).mp he.symm
    have heq : f.f =ᵐ[Q] 0 := hac.ae_le hh
    rw [integral_congr_ae heq] at h
    simp only [Pi.zero_apply,integral_zero] at h
    linarith
  · exact he

namespace PrivateBit

variable {p q : ℝ}

theorem large_probability (h : p < q) (hb : q ≤ 1/2) (hp : 0.001 ≤ p)
    (hh : q-p ≤ 0.001*p+0.000002) : 1000000*bitDistance p q ≤ 0.38 := by
  have hp' : 0 ≤ p := by linarith
  have hq : 0 ≤ q := hp'.trans h.le
  have hu : √p ≤ 0.71 := by rw [Real.sqrt_le_iff];constructor <;> linarith
  have hl : 0.031 ≤ √p := Real.le_sqrt_of_sq_le (by linarith)
  have he := mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg p)
  rw [← sq,Real.sq_sqrt hp'] at he
  have hz := Real.sqrt_le_sqrt h.le
  have h₁ : √q-√p ≤ 0.00039 := by
    apply le_of_mul_le_mul_right _ (show 0 < √p by linarith)
    nlinarith only [sq_nonneg (√q-√p),Real.sq_sqrt hp',Real.sq_sqrt hq,hh,he,hl]
  have h₂ := pow_le_pow_left₀ (sub_nonneg.mpr hz) h₁ 2
  have h₃ := (bitDistance_upper hp' h.le (by linarith)).trans
    (div_le_div₀ (by positivity) h₂ (show (0:ℝ) < 1/2 by norm_num) (by linarith))
  linarith

theorem small_probability (hp : 0 < p) (h : p < q) (hb : p < 0.001)
    (hh : q-p ≤ 0.001*p+0.000002)
    (hs : ∀ l : ℝ, 1.001 ≤ l → q/l-p ≤ support l (cut l)) :
    1000000*bitDistance p q ≤ 0.38 := by
  have hq : q < 0.00101 := by linarith
  have h₁ : (√q-√p)^2 ≤ 0.0006159^2 := by
    rcases le_or_gt 1.001 (√q/√p) with hl|hl
    · have hd := mul_le_mul_of_nonneg_left (hs _ hl) (show 0 ≤ √q/√p-1 by linarith)
      rw [support_root_eq hp (hp.trans h)] at hd
      exact hd.trans ((support_root (by linarith) _).trans
        (diff_sq (show 3.78 ≤ cut (√q/√p) from le_max_right _ _)))
    · rw [div_lt_iff₀ (Real.sqrt_pos_of_pos hp)] at hl
      have hu : √p ≤ 0.032 := by rw [Real.sqrt_le_iff];constructor <;> linarith
      exact pow_le_pow_left₀ (sub_nonneg.mpr (Real.sqrt_le_sqrt h.le)) (by linarith) 2
  have h₂ := (bitDistance_upper hp.le h.le (by linarith)).trans
    (div_le_div₀ (by positivity) h₁ (show (0:ℝ) < 0.99899 by norm_num) (by linarith))
  norm_num at h₂
  linarith

end PrivateBit

end
end V8.RealModel
