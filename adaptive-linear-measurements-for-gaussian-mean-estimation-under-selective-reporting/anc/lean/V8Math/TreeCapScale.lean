import V8Math.TreeRiskScale
import V8Math.TreeLogStd

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 460000

namespace V8.RealModel
noncomputable section
namespace Search

theorem cap_envelopes_small {C β ρ : ℝ} (hC : 0 < C) (hβ : 0 < β) (hρ : 0 < ρ) :
    ∃ H ζ K : ℝ, 1 ≤ H ∧ 0 < ζ ∧ ζ ≤ 1 ∧ 1 ≤ K ∧
      ∀ k ≥ K, 4*H^2 ≤ k ∧
        6*(14*C/k+4*H*√(2*ζ*k)/√k+192*C/H^2) ≤ β ∧
        6*(2*√ζ*√(2*k)+√(32*C)/2) ≤ ρ*√k := by
  let H := max 1 √(3456*C/β)
  let ζ := min 1 (min ((β/(72*H))^2/2) ((ρ/24)^2/2))
  let K := max 1 (max (4*H^2) (max (252*C/β) (1152*C/ρ^2)))
  have hH : 1 ≤ H := le_max_left _ _
  have hH0 : 0 < H := zero_lt_one.trans_le hH
  have hζ : 0 < ζ := by dsimp [ζ]; positivity
  have hHb : 1152*C/H^2 ≤ β/3 := by
    have hsq : 3456*C/β ≤ H^2 := by
      calc
        _ = (√(3456*C/β))^2 := (sq_sqrt (by positivity)).symm
        _ ≤ _ := pow_le_pow_left₀ (sqrt_nonneg _) (le_max_right _ _) 2
    have h := (div_le_iff₀ hβ).mp hsq
    apply (div_le_iff₀ (sq_pos_of_pos hH0)).mpr
    linarith only [h]
  have hζβ : √(2*ζ) ≤ β/(72*H) := by
    have h : ζ ≤ (β/(72*H))^2/2 := (min_le_right _ _).trans (min_le_left _ _)
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    linarith only [h]
  have hζρ : √(2*ζ) ≤ ρ/24 := by
    have h : ζ ≤ (ρ/24)^2/2 := (min_le_right _ _).trans (min_le_right _ _)
    apply (sq_le_sq₀ (sqrt_nonneg _) (by positivity)).mp
    rw [sq_sqrt (by positivity)]
    linarith only [h]
  refine ⟨H,ζ,K,hH,hζ,min_le_left _ _,le_max_left _ _,?_⟩
  intro k hk
  have hk1 : 1 ≤ k := (le_max_left _ _).trans hk
  have hk0 := zero_lt_one.trans_le hk1
  have hs := sqrt_pos.mpr hk0
  have hkH : 4*H^2 ≤ k := ((le_max_left _ _).trans (le_max_right _ _)).trans hk
  have hkC : 252*C/β ≤ k := ((le_max_left _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hk
  have hkR : 1152*C/ρ^2 ≤ k := ((le_max_right _ _).trans
    ((le_max_right _ _).trans (le_max_right _ _))).trans hk
  have hLow : 84*C/k ≤ β/3 := by
    have h := (div_le_iff₀ hβ).mp hkC
    exact (div_le_iff₀ hk0).mpr (by linarith only [h])
  have hNear : 24*H*√(2*ζ) ≤ β/3 := by
    have h := (le_div_iff₀ (by positivity : 0 < 72*H)).mp hζβ
    linarith only [h]
  have hA : √(2*ζ*k)/√k=√(2*ζ) := by
    rw [sqrt_mul (by positivity : 0 ≤ 2*ζ),mul_div_assoc,div_self hs.ne',mul_one]
  have hB : √ζ*√(2*k)=√(2*ζ)*√k := by
    rw [← sqrt_mul hζ.le,← sqrt_mul (by positivity : 0 ≤ 2*ζ)]
    ring_nf
  have hFar : 3*√(32*C) ≤ ρ*√k/2 := by
    have h := (div_le_iff₀ (sq_pos_of_pos hρ)).mp hkR
    apply (sq_le_sq₀ (by positivity) (by positivity)).mp
    rw [mul_pow,sq_sqrt (by positivity),div_pow,mul_pow,sq_sqrt hk0.le]
    linarith only [h]
  have hMain : 12*√(2*ζ)*√k ≤ ρ*√k/2 := by
    have h := mul_le_mul_of_nonneg_right hζρ hs.le
    linarith only [h]
  refine ⟨hkH,?_,?_⟩
  · rw [show 4*H*√(2*ζ*k)/√k = 4*H*(√(2*ζ*k)/√k) by ring,hA]
    calc
      _ = 84*C/k+24*H*√(2*ζ)+1152*C/H^2 := by ring
      _ ≤ _ := by linarith only [hLow,hNear,hHb]
  · rw [show 2*√ζ*√(2*k) = 2*(√ζ*√(2*k)) by ring,hB]
    linarith only [hFar,hMain]

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem half_difference_moments {E F : Ω → ℝ} (hE : MemLp E 2 P) (hF : MemLp F 2 P)
    {b s : ℝ} (hs : 0 ≤ s)
    (hEb : |∫ ω, E ω ∂P| ≤ b) (hFb : |∫ ω, F ω ∂P| ≤ b)
    (hEs : √(∫ ω, E ω^2 ∂P) ≤ s) (hFs : √(∫ ω, F ω^2 ∂P) ≤ s) :
    let D := fun ω => (E ω-F ω)/2
    MemLp D 2 P ∧ |∫ ω, D ω ∂P| ≤ b ∧ √(∫ ω, D ω^2 ∂P) ≤ s := by
  intro D
  have hD : MemLp D 2 P := by
    convert (hE.sub hF).const_smul ((2:ℝ)⁻¹) using 1
    funext ω
    change (E ω-F ω)/2 = (2:ℝ)⁻¹*(E ω-F ω)
    ring
  have hEi := hE.integrable (by norm_num)
  have hFi := hF.integrable (by norm_num)
  refine ⟨hD,?_,?_⟩
  · change |∫ ω, (E ω-F ω)/2 ∂P| ≤ b
    rw [integral_div,integral_sub hEi hFi,abs_div,abs_of_pos (by norm_num : 0 < (2:ℝ))]
    have h := abs_sub_le (∫ ω, E ω ∂P) 0 (∫ ω, F ω ∂P)
    rw [sub_zero,zero_sub,abs_neg] at h
    exact (div_le_iff₀ (show 0 < (2:ℝ) by norm_num)).mpr (by linarith only [h,hEb,hFb])
  have hE2 := (memLp_two_iff_integrable_sq hE.aestronglyMeasurable).mp hE
  have hF2 := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).mp hF
  have hD2 := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).mp hD
  have he := (sq_le_sq₀ (sqrt_nonneg _) hs).mpr hEs
  have hf := (sq_le_sq₀ (sqrt_nonneg _) hs).mpr hFs
  rw [sq_sqrt (integral_nonneg fun _ => sq_nonneg _)] at he hf
  have hI := integral_mono hD2 ((hE2.add hF2).div_const 2) (fun ω => by
    change ((E ω-F ω)/2)^2 ≤ (E ω^2+F ω^2)/2
    nlinarith only [sq_nonneg (E ω+F ω)])
  change (∫ ω, D ω^2 ∂P) ≤ ∫ ω, (E ω^2+F ω^2)/2 ∂P at hI
  rw [integral_div,integral_add hE2 hF2] at hI
  have h : (∫ ω, D ω^2 ∂P) ≤ s^2 := by linarith only [hI,he,hf]
  simpa only [sqrt_sq hs] using sqrt_le_sqrt h

end Search
end
end V8.RealModel
