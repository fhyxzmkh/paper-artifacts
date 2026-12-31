import V8Math.EntropyWeight

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology
open InformationTheory
variable {f : ℝ → ℝ} {g : ℕ → ℝ → ℝ}

theorem xlog_envelope {x y : ℝ} (hx : 0 ≤ x) (hy : x ≤ y) :
    |x * Real.log x| ≤ |y * Real.log y| + 1 := by
  have hh := klFun_nonneg hx
  rw [klFun_apply] at hh
  refine abs_le.mpr ⟨by linarith [abs_nonneg (y*Real.log y)],?_⟩
  by_cases he : x ≤ 1
  · have hl := Real.log_nonpos hx he
    linarith [mul_nonpos_of_nonneg_of_nonpos hx hl,abs_nonneg (y*Real.log y)]
  have hh' := mul_le_mul hy (Real.log_le_log (by linarith) hy) (Real.log_nonneg (le_of_not_ge he))
    (hx.trans hy)
  exact hh'.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))

theorem EntropyWeight.const {M : ℝ} (hm : 0 < M) : EntropyWeight (fun _ => M) := by
  exact ⟨measurable_const,fun _ => hm.le,integrable_const _,
    (standardG_memLp.integrable (by norm_num)).mul_const _,integrable_const _,
    by simpa only [gMass,integral_const,probReal_univ,one_smul] using hm⟩

theorem EntropyWeight.dominate {h : ℝ → ℝ} (hh : EntropyWeight h) (mf : Measurable f)
    (hf : ∀ x, 0 ≤ f x) (hb : ∀ x, f x ≤ h x) (hp : 0 < gMass f) :
    EntropyWeight f := by
  refine ⟨mf,hf,hh.integrable.mono' mf.aestronglyMeasurable ?_,
    hh.first.abs.mono' (measurable_id'.mul mf).aestronglyMeasurable ?_,
    (hh.logInt.abs.add (integrable_const 1)).mono'
      (mf.mul mf.log).aestronglyMeasurable ?_,hp⟩
  · exact ae_of_all _ fun x => (Real.norm_of_nonneg (hf x)).trans_le (hb x)
  · refine ae_of_all _ fun x => ?_
    simp only [Real.norm_eq_abs,abs_mul,abs_of_nonneg (hf x),
      abs_of_nonneg (hh.nonneg x)]
    exact mul_le_mul_of_nonneg_left (hb x) (abs_nonneg x)
  · exact ae_of_all _ fun x => xlog_envelope (hf x) (hb x)

theorem EntropyLimit.dominated {h : ℝ → ℝ} (hh : EntropyWeight h)
    (mg : ∀ n, Measurable (g n)) (hg : ∀ n x, 0 ≤ g n x) (hb : ∀ n x, g n x ≤ h x)
    (he : ∀ᵐ x ∂standardG, Tendsto (fun n => g n x) atTop (𝓝 (f x))) :
    EntropyLimit g f := by
  refine ⟨he,?_,?_,?_⟩
  · exact tendsto_integral_of_dominated_convergence h
      (fun n => (mg n).aestronglyMeasurable) hh.integrable
      (fun n => ae_of_all _ fun x => (Real.norm_of_nonneg (hg n x)).trans_le (hb n x)) he
  · refine tendsto_integral_of_dominated_convergence (fun x => |x*h x|)
      (F := fun n x => x*g n x) (f := fun x => x*f x)
      (fun n => (measurable_id'.mul (mg n)).aestronglyMeasurable) hh.first.abs ?_ ?_
    · intro n
      refine ae_of_all _ fun x => ?_
      rw [Real.norm_eq_abs,abs_mul,abs_mul,abs_of_nonneg (hg n x),abs_of_nonneg (hh.nonneg x)]
      exact mul_le_mul_of_nonneg_left (hb n x) (abs_nonneg x)
    · exact he.mono fun x hx => hx.const_mul x
  · refine tendsto_integral_of_dominated_convergence (fun x => |h x*Real.log (h x)|+1)
      (F := fun n x => g n x*Real.log (g n x)) (f := fun x => f x*Real.log (f x))
      (fun n => ((mg n).mul (mg n).log).aestronglyMeasurable)
      (hh.logInt.abs.add (integrable_const 1))
      (fun n => ae_of_all _ fun x => xlog_envelope (hg n x) (hb n x)) ?_
    exact he.mono fun x hx => (Real.continuous_mul_log.tendsto (f x)).comp hx

end
end V8.RealModel
