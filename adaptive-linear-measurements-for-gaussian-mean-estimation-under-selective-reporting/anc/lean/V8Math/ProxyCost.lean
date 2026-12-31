import V8Math.GramGap
import V8Math.SteinUndo

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- Information fraction assigned to one column after redirecting its velocity. -/
def proxyDen (w p : ℝ) := 1-p+w*p
def proxyCost (w p : ℝ) := w*p/proxyDen w p

variable {w p : ℝ}

theorem proxy_den (hw : 0 < w) (hp : p ∈ Icc (0:ℝ) 1) : 0 < proxyDen w p := by
  unfold proxyDen
  rcases eq_or_lt_of_le hp.1 with h|h
  · rw [← h];norm_num
  exact add_pos_of_nonneg_of_pos (sub_nonneg.mpr hp.2) (mul_pos hw h)

theorem proxy_bounds (hw : w ∈ Ioc (0:ℝ) 1) (hp : p ∈ Icc (0:ℝ) 1) :
    proxyCost w p ∈ Icc (0:ℝ) p := by
  have hd := proxy_den hw.1 hp
  rw [proxyCost,mem_Icc,div_le_iff₀ hd]
  refine ⟨div_nonneg (mul_nonneg hw.1.le hp.1) hd.le,?_⟩
  unfold proxyDen
  linarith only [mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sub_nonneg.mpr hw.2)]

theorem proxy_expr (hw : 0 < w) (p : ℝ) :
    proxyCost w p = p/(1+(w⁻¹-1)*(1-p)) := by
  have he : proxyDen w p = w*(1+(w⁻¹-1)*(1-p)) := by
    unfold proxyDen;field_simp;ring
  rw [proxyCost,he,mul_div_mul_left _ _ hw.ne']

theorem proxy_energy (hw : 0 < w) (hp : p ∈ Icc (0:ℝ) 1) :
    (proxyCost w p)^2 + w * (p*(1-p)/proxyDen w p^2) = proxyCost w p := by
  have hd := proxy_den hw hp
  rw [proxyCost];field_simp
  unfold proxyDen;ring

theorem proxy_minimum (hw : 0 < w) (hp : p ∈ Ico (0:ℝ) 1) (d : ℝ) :
    d^2+w*(1-d)^2*p/(1-p)-proxyCost w p =
      proxyDen w p/(1-p)*(d-proxyCost w p)^2 := by
  have hd := proxy_den hw (show p ∈ Icc (0:ℝ) 1 from ⟨hp.1,hp.2.le⟩)
  have hp' := sub_pos.mpr hp.2
  rw [proxyCost];field_simp
  unfold proxyDen;ring

theorem proxy_optimal (hw : 0 < w) (hp : p ∈ Ico (0:ℝ) 1) (d : ℝ) :
    proxyCost w p ≤ d^2+w*(1-d)^2*p/(1-p) := by
  rw [← sub_nonneg,proxy_minimum hw hp]
  exact mul_nonneg (div_nonneg (proxy_den hw ⟨hp.1,hp.2.le⟩).le
    (sub_nonneg.mpr hp.2.le)) (sq_nonneg _)

theorem proxy_one (hw : 0 < w) : proxyCost w 1 = 1 := by
  simp [proxyCost,proxyDen,hw.ne']

end
end V8.RealModel
