import V8Math.BaselineGrowth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem bitDistance_symm (p q : ℝ) : bitDistance p q = bitDistance q p := by
  unfold bitDistance
  ring

theorem root_diff_small {p q b : ℝ} (hb : 0 < b) (hp : b ≤ p) (hq : 0 ≤ q) :
    (√q-√p)^2 ≤ (q-p)^2/b := by
  have hh := hb.trans_le hp
  rw [le_div_iff₀ hb]
  have he : b ≤ (√q+√p)^2 := by
    apply hp.trans
    conv_lhs => rw [← Real.sq_sqrt hh.le]
    exact pow_le_pow_left₀ (Real.sqrt_nonneg _) (le_add_of_nonneg_left (Real.sqrt_nonneg _)) _
  refine (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq ?_
  rw [← mul_pow,mul_comm _ (√q+√p),← sq_sub_sq,Real.sq_sqrt hq,Real.sq_sqrt hh.le]

theorem binomial_change {p q b : ℝ} (hb : 0 < b) (hp : p ∈ Icc b (1-b))
    (hq : q ∈ Icc (0:ℝ) 1) : bitDistance p q ≤ 2*(q-p)^2/b := by
  have h₁ := root_diff_small hb hp.1 hq.1
  have h₂ := root_diff_small hb (show b ≤ 1-p by linarith [hp.2]) (sub_nonneg.mpr hq.2)
  rw [sub_sub_sub_cancel_left] at h₂
  rw [bitDistance,show (√(1-p)-√(1-q))^2 = (√(1-q)-√(1-p))^2 by ring,
    show 2*(q-p)^2/b = (q-p)^2/b+(p-q)^2/b by ring]
  exact add_le_add h₁ h₂

namespace Encoder

theorem spread_le (f : Encoder) (x : ℝ) :
    f.spread x ≤ f.meanBit x ∧ f.spread x ≤ 1-f.meanBit x := by
  have ht (a : ℝ) : f.spread x ≤ ∫ y, |f.f y-a| ∂gaussianReal x 1 := by
    apply csInf_le _ (mem_range_self a)
    refine ⟨0,?_⟩
    rintro _ ⟨c,rfl⟩
    exact integral_nonneg fun _ => abs_nonneg _
  constructor
  · simpa only [sub_zero,abs_of_nonneg (f.valid _).1] using! ht 0
  · have h := ht 1
    simp_rw [abs_of_nonpos (sub_nonpos.mpr (f.valid _).2),neg_sub] at h
    rw [integral_sub (integrable_const _) (f.integrable _),integral_const,probReal_univ,
      one_smul] at h
    exact h

theorem in_middle {f : Encoder} {p x b : ℝ} (h : f.meanBit x ∈ Icc b (1-b))
    (hp : p ∈ bitRange x (1/2) f.f) : p ∈ Icc (b/2) (1-b/2) := by
  rw [f.half_interval] at hp
  obtain ⟨hl,hu⟩ := hp
  unfold lower at hl
  unfold upper at hu
  exact ⟨by linarith [(f.spread_le x).1,h.1],by linarith [(f.spread_le x).2,h.2]⟩

theorem nearby_gap (f : Encoder) {x y : ℝ} (h : x < y) (hd : y-x ≤ 0.41) :
    f.lower y-f.upper x ≤ Q (PrivateBit.root (y-x))/2 := by
  obtain ⟨hl,el⟩ := f.lower_layer y
  obtain ⟨hu,eu⟩ := f.upper_layer x
  have he : PrivateBit.gap (y-x) ≤ Q (PrivateBit.root (y-x))/2 :=
    sub_le_self _ (mul_nonneg (by norm_num) (Q_pos _).le)
  have hh := integral_mono (hl.sub hu) (integrable_const (Q (PrivateBit.root (y-x))/2))
    (fun z => PrivateBit.interval_gap h hd (f.level_meas z)
      (div_nonneg (Q_pos _).le (by norm_num)) he)
  simp only [Pi.sub_apply] at hh
  rwa [integral_sub hl hu,el,eu,integral_const,probReal_univ,one_smul] at hh

end Encoder

end
end V8.RealModel
