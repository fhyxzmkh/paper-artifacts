import V8Math.TreeLogStd
import V8Math.PilotGood

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel
noncomputable section
namespace Search

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem cap_mean_difference_le {X Y : Ω → ℝ} (k : ℝ) (hX : Integrable X P) (hY : Integrable Y P)
    (hi : Integrable (fun z => (X z-Y z)^2) P) {C : ℝ}
    (hC : (∫ z, (X z-Y z)^2 ∂P) ≤ C) :
    |(∫ z, min (X z) k ∂P)-(∫ z, min (Y z) k ∂P)| ≤ √C := by
  let F := fun z => min (X z) k-min (Y z) k
  have hX' : Integrable (fun z => min (X z) k) P := hX.inf (integrable_const _)
  have hY' : Integrable (fun z => min (Y z) k) P := hY.inf (integrable_const _)
  have hI := cap_difference_second k hX.aemeasurable hY.aemeasurable hi
  have hLp : MemLp F 2 P :=
    (memLp_two_iff_integrable_sq (hX'.sub hY').aestronglyMeasurable).mpr hI.1
  have h := integral_cauchy hLp (memLp_const (1:ℝ) : MemLp (fun _ : Ω => (1:ℝ)) 2 P)
  simp only [mul_one,one_pow,integral_const,probReal_univ,one_smul,sqrt_one] at h
  rw [← integral_sub hX' hY']
  exact h.trans (sqrt_le_sqrt (hI.2.trans hC))

private theorem log_distance_bounds {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (y-x)/y ≤ log y-log x ∧ log y-log x ≤ (y-x)/x := by
  have h₁ := log_le_sub_one_of_pos (div_pos hx hy)
  have h₂ := log_le_sub_one_of_pos (div_pos hy hx)
  rw [log_div hx.ne' hy.ne'] at h₁
  rw [log_div hy.ne' hx.ne'] at h₂
  constructor
  · rw [sub_div,div_self hy.ne']
    linarith only [h₁]
  · rwa [sub_div,div_self hx.ne']

theorem intensity_log_gap {k x : ℝ} (hk : 0 < k) (hx : 0 < x)
    (hlo : k/2 ≤ x) (hhi : x ≤ 2*k) :
    |x-k|/(2*k) ≤ |log x-log k| ∧ |log x-log k| ≤ 2*|x-k|/k := by
  rcases le_total x k with h|h
  · have hh := log_distance_bounds hx hk
    rw [abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonpos (sub_nonpos.mpr (log_le_log hx h)),neg_sub,neg_sub]
    refine ⟨(div_le_div_of_nonneg_left (sub_nonneg.mpr h) hk (by linarith)).trans hh.1,hh.2.trans ?_⟩
    rw [show 2*(k-x)/k=(k-x)/(k/2) by ring]
    exact div_le_div_of_nonneg_left (sub_nonneg.mpr h) (by positivity) hlo
  · have hh := log_distance_bounds hk hx
    rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (log_le_log hk h))]
    exact ⟨(div_le_div_of_nonneg_left (sub_nonneg.mpr h) hx hhi).trans hh.1,
      hh.2.trans (div_le_div_of_nonneg_right (by linarith) hk.le)⟩

def lowCapBiasEnvelope (k C s : ℝ) : ℝ :=
  (Iic (log (k/2))).indicator (fun s => (12*C/k^2)*exp s) s

def highCapBiasEnvelope (k C s : ℝ) : ℝ :=
  (Ici (log (2*k))).indicator (fun s => 16*C*exp (-s)) s

def nearCapBiasEnvelope (k ζ H s : ℝ) : ℝ :=
  (Icc (log k-2*H/√k) (log k+2*H/√k)).indicator (fun _ => √(2*ζ*k)) s

def middleCapBiasEnvelope (k C H s : ℝ) : ℝ :=
  {x : ℝ | H/(2*√k) ≤ |x-log k|}.indicator (fun x => 48*C/k/|x-log k|^3) s

def capBiasLogEnvelope (k ζ C H s : ℝ) : ℝ :=
  lowCapBiasEnvelope k C s + highCapBiasEnvelope k C s +
    nearCapBiasEnvelope k ζ H s + middleCapBiasEnvelope k C H s

theorem capBiasLogEnvelope_nonneg {k ζ C H : ℝ} (hk : 0 < k) (hC : 0 ≤ C) (s : ℝ) :
    0 ≤ capBiasLogEnvelope k ζ C H s := by
  have h₁ : 0 ≤ lowCapBiasEnvelope k C s := indicator_nonneg (fun _ _ => by positivity) _
  have h₂ : 0 ≤ highCapBiasEnvelope k C s := indicator_nonneg (fun _ _ => by positivity) _
  have h₃ : 0 ≤ nearCapBiasEnvelope k ζ H s := indicator_nonneg (fun _ _ => sqrt_nonneg _) _
  have h₄ : 0 ≤ middleCapBiasEnvelope k C H s := indicator_nonneg (fun _ _ =>
    div_nonneg (by positivity) (pow_nonneg (abs_nonneg _) _)) _
  exact add_nonneg (add_nonneg (add_nonneg h₁ h₂) h₃) h₄

theorem capBiasLogEnvelope_ge {k ζ C H : ℝ} (hk : 1 ≤ k) (hζ : 0 ≤ ζ) (hC : 0 ≤ C)
    (hH : 0 < H) (hHK : 4*H^2 ≤ k) {x : ℝ} (hx : 0 < x) :
    (if |x-k| ≤ H*√k then √(ζ*x) else C*(x+x^2)/|x-k|^3) ≤
      capBiasLogEnvelope k ζ C H (log x) := by
  have hk0 : 0 < k := zero_lt_one.trans_le hk
  have hs := sqrt_pos.mpr hk0
  have hS := sq_sqrt hk0.le
  have hH' : H*√k ≤ k/2 := by
    have hh : (2*H)^2 ≤ (√k)^2 := by nlinarith only [hHK,hS]
    have he : 2*H ≤ √k := sq_le_sq₀ (by positivity) hs.le |>.mp hh
    nlinarith only [mul_le_mul_of_nonneg_right he hs.le,hS]
  have h₁ : 0 ≤ lowCapBiasEnvelope k C (log x) := indicator_nonneg (fun _ _ => by positivity) _
  have h₂ : 0 ≤ highCapBiasEnvelope k C (log x) := indicator_nonneg (fun _ _ => by positivity) _
  have h₃ : 0 ≤ nearCapBiasEnvelope k ζ H (log x) := indicator_nonneg (fun _ _ => sqrt_nonneg _) _
  have h₄ : 0 ≤ middleCapBiasEnvelope k C H (log x) := indicator_nonneg (fun _ _ =>
    div_nonneg (by positivity) (pow_nonneg (abs_nonneg _) _)) _
  by_cases hn : |x-k| ≤ H*√k
  · rw [ite_eq_left hn]
    have hh := abs_le.mp hn
    have hlo : k/2 ≤ x := by linarith only [hH',hh.1]
    have hhi : x ≤ 2*k := by linarith only [hH',hh.2,hk]
    have hl := (intensity_log_gap hk0 hx hlo hhi).2
    have hd : |log x-log k| ≤ 2*H/√k := by
      refine hl.trans ?_
      calc
        _ ≤ 2*(H*√k)/k := by gcongr
        _ = _ := by
          apply (div_eq_div_iff (by positivity) (by positivity)).mpr
          nlinarith only [congrArg (fun v : ℝ => 2*H*v) hS]
    have hi : log x ∈ Icc (log k-2*H/√k) (log k+2*H/√k) := by
      have hh' := abs_le.mp hd
      exact ⟨by linarith only [hh'.1],by linarith only [hh'.2]⟩
    have hr : √(ζ*x) ≤ √(2*ζ*k) := sqrt_le_sqrt
      ((mul_le_mul_of_nonneg_left hhi hζ).trans_eq (by ring))
    unfold capBiasLogEnvelope nearCapBiasEnvelope
    rw [indicator_of_mem hi]
    linarith only [hr,h₁,h₂,h₄]
  · rw [ite_eq_right hn]
    have hd0 : 0 < |x-k| := (mul_pos hH hs).trans (lt_of_not_ge hn)
    rcases le_or_gt x (k/2) with hLow|hLow
    · have hterm : C*(x+x^2)/|x-k|^3 ≤ (12*C/k^2)*x := by
        have hg : k/2 ≤ |x-k| := by
          rw [abs_of_nonpos (sub_nonpos.mpr (hLow.trans (by linarith)))]
          linarith only [hLow]
        have hx2 : x+x^2 ≤ (3/2)*k*x := by
          nlinarith only [mul_le_mul_of_nonneg_right hLow hx.le,
            mul_le_mul_of_nonneg_right hk hx.le]
        calc
          _ ≤ (C*((3/2)*k*x))/(k/2)^3 := div_le_div₀
            (by positivity) (mul_le_mul_of_nonneg_left hx2 hC) (by positivity)
            (pow_le_pow_left₀ (by positivity) hg _)
          _ = _ := by field_simp; ring
      have hlog : log x ∈ Iic (log (k/2)) := log_le_log hx hLow
      unfold capBiasLogEnvelope lowCapBiasEnvelope
      rw [indicator_of_mem hlog,exp_log hx]
      linarith only [hterm,h₂,h₃,h₄]
    · rcases le_or_gt (2*k) x with hHigh|hHigh
      · have hterm : C*(x+x^2)/|x-k|^3 ≤ 16*C*x⁻¹ := by
          have hg : x/2 ≤ |x-k| := by
            rw [abs_of_nonneg (sub_nonneg.mpr ((show k ≤ 2*k by linarith).trans hHigh))]
            linarith only [hHigh]
          have hx2 : x+x^2 ≤ 2*x^2 := by
            nlinarith only [mul_le_mul_of_nonneg_right (show 1 ≤ x by linarith) hx.le]
          calc
            _ ≤ (C*(2*x^2))/(x/2)^3 := div_le_div₀
              (by positivity) (mul_le_mul_of_nonneg_left hx2 hC) (by positivity)
              (pow_le_pow_left₀ (by positivity) hg _)
            _ = _ := by field_simp; ring
        have hlog : log x ∈ Ici (log (2*k)) := log_le_log (by positivity) hHigh
        unfold capBiasLogEnvelope highCapBiasEnvelope
        rw [indicator_of_mem hlog,exp_neg,exp_log hx]
        linarith only [hterm,h₁,h₃,h₄]
      · have hG := intensity_log_gap hk0 hx hLow.le hHigh.le
        have hd : H/(2*√k) ≤ |log x-log k| := by
          calc
            _ = (H*√k)/(2*k) := by
              apply (div_eq_div_iff (by positivity) (by positivity)).mpr
              nlinarith only [congrArg (fun v : ℝ => 2*H*v) hS]
            _ ≤ |x-k|/(2*k) := div_le_div_of_nonneg_right (lt_of_not_ge hn).le (by positivity)
            _ ≤ _ := hG.1
        have hd' : 0 < |log x-log k| := (by positivity : 0 < H/(2*√k)).trans_le hd
        have hg : (k/2)*|log x-log k| ≤ |x-k| := by
          have := mul_le_mul_of_nonneg_left hG.2 (show 0 ≤ k/2 by positivity)
          have he : (k/2)*(2*|x-k|/k) = |x-k| := by field_simp
          rwa [he] at this
        have hx2 : x+x^2 ≤ 6*k^2 := by
          have hh := pow_le_pow_left₀ hx.le hHigh.le 2
          nlinarith only [hh,hHigh.le,mul_le_mul_of_nonneg_right hk hk0.le]
        have hterm : C*(x+x^2)/|x-k|^3 ≤ 48*C/k/|log x-log k|^3 := by
          calc
            _ ≤ C*(6*k^2)/(((k/2)*|log x-log k|)^3) := div_le_div₀
              (by positivity) (mul_le_mul_of_nonneg_left hx2 hC) (by positivity)
              (pow_le_pow_left₀ (by positivity) hg _)
            _ = _ := by field_simp; ring
        unfold capBiasLogEnvelope middleCapBiasEnvelope
        rw [indicator_of_mem (show log x ∈ {s : ℝ | H/(2*√k) ≤ |s-log k|} from hd)]
        linarith only [hterm,h₁,h₂,h₃]

end Search
end
end V8.RealModel

