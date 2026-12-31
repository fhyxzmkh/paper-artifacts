import V8Math.ProjectedKernel
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.Bochner.Basic

open Real MeasureTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

private theorem abs_change_of_deriv {f : ℝ → ℝ} {C : ℝ}
    (hf : Differentiable ℝ f) (h : ∀ u, |deriv f u| ≤ C) (x y : ℝ) :
    |f x-f y| ≤ C*|x-y| := by
  simpa only [Real.norm_eq_abs] using
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (fun u _ => hf u) (fun u _ => by rw [Real.norm_eq_abs]; exact h u) (mem_univ y) (mem_univ x)

private theorem weighted_response_bound {P : Measure ℝ} {ρ s f : ℝ → ℝ} {t C₀ C₁ : ℝ}
    (mρ : Measurable ρ) (ms : Measurable s) (mf : Measurable f)
    (hi : Integrable (fun x => ρ x*s x) P) (hj : Integrable (fun x => |ρ x| *s x^2) P)
    (hC₁ : 0 ≤ C₁) (h₀ : |f 0| ≤ C₀) (hF : ∀ u, |f u-f 0| ≤ C₁*|u|) (ht : |t| ≤ 1) :
    Integrable (fun x => ρ x*s x*f (t*s x)) P ∧
    |∫ x, ρ x*s x*f (t*s x) ∂P| ≤ C₀*|∫ x, ρ x*s x ∂P| +C₁*(∫ x, |ρ x| *s x^2 ∂P) := by
  let r (x : ℝ) := ρ x*s x*(f (t*s x)-f 0)
  let c (x : ℝ) := ρ x*s x*f 0
  have hm : Measurable r :=
    (mρ.mul ms).mul ((mf.comp (ms.const_mul t)).sub measurable_const)
  have hr (x : ℝ) : |r x| ≤ C₁*(|ρ x| *s x^2) := by
    have ho : |f (t*s x)-f 0| ≤ C₁*|s x| := (hF (t*s x)).trans (by
      rw [abs_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) ht) hC₁)
    calc
      _ = |ρ x| *|s x| *|f (t*s x)-f 0| := by simp only [r, abs_mul]
      _ ≤ |ρ x| *|s x| *(C₁*|s x|) :=
        mul_le_mul_of_nonneg_left ho (mul_nonneg (abs_nonneg _) (abs_nonneg _))
      _ = _ := by rw [← sq_abs (s x)]; ring
  have hir : Integrable r P := (hj.const_mul C₁).mono' hm.aestronglyMeasurable
    (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hr x)
  have hic : Integrable c P := hi.mul_const _
  have hec : (∫ x, c x ∂P) = (∫ x, ρ x*s x ∂P)*f 0 := integral_mul_const _ _
  have heq : (fun x => ρ x*s x*f (t*s x)) = r+c := by
    funext x
    simp only [Pi.add_apply, r, c]
    ring
  rw [heq]
  refine ⟨hir.add hic, ?_⟩
  change |∫ x, r x+c x ∂P| ≤ _
  rw [integral_add hir hic, hec]
  have hR : |∫ x, r x ∂P| ≤ C₁*(∫ x, |ρ x| *s x^2 ∂P) := by
    have hnorm : |∫ x, r x ∂P| ≤ ∫ x, |r x| ∂P := by
      simpa only [Real.norm_eq_abs] using norm_integral_le_integral_norm r
    have hk := integral_mono hir.abs (hj.const_mul C₁) hr
    rw [integral_const_mul] at hk
    exact hnorm.trans hk
  calc
    _ ≤ |∫ x, r x ∂P| +|(∫ x, ρ x*s x ∂P)*f 0| := abs_add_le _ _
    _ = |∫ x, r x ∂P| +|∫ x, ρ x*s x ∂P| *|f 0| := by rw [abs_mul]
    _ ≤ C₁*(∫ x, |ρ x| *s x^2 ∂P)+|∫ x, ρ x*s x ∂P| *C₀ :=
      add_le_add hR (mul_le_mul_of_nonneg_left h₀ (abs_nonneg _))
    _ = _ := by ring

/-- The conditional Taylor coefficient \(b(t,z)\) appearing in the off-diagonal drift. -/
def projectedResponse (θ ψ : ℝ) (P : Measure ℝ) (ρ s : ℝ → ℝ) (t z : ℝ) :=
  ∫ x, ρ x*s x*projectedCurvature θ ψ (z+t*s x) ∂P

/-- The precise magnitude and spatial Lipschitz bounds for \(b(t,z)\) in F.1. -/
theorem projected_response_bounds {θ ψ t : ℝ} {P : Measure ℝ} {ρ s : ℝ → ℝ}
    (hθ : |θ| ≤ 1) (hψ : ψ ≤ 0) (ht : |t| ≤ 1) (mρ : Measurable ρ) (ms : Measurable s)
    (hi : Integrable (fun x => ρ x*s x) P) (hj : Integrable (fun x => |ρ x| *s x^2) P)
    (z v : ℝ) :
    |projectedResponse θ ψ P ρ s t z| ≤
        (64/27)*|∫ x, ρ x*s x ∂P| +10*(∫ x, |ρ x| *s x^2 ∂P) ∧
    |projectedResponse θ ψ P ρ s t z - projectedResponse θ ψ P ρ s t v| ≤
        (10*|∫ x, ρ x*s x ∂P| +46*(∫ x, |ρ x| *s x^2 ∂P))*|z-v| := by
  let k := projectedCurvature θ ψ
  have hk : Differentiable ℝ k := fun x => (projected_curvature_deriv θ ψ x).differentiableAt
  have htan : Differentiable ℝ tanh := by
    rw [show tanh = (fun x => sinh x / cosh x) from funext fun x => tanh_eq_sinh_div_cosh x]
    exact differentiable_sinh.div differentiable_cosh (fun x => (cosh_pos x).ne')
  have hk' : Differentiable ℝ (deriv k) := by
    rw [show deriv k = (fun x => k x * (-θ - 3*tanh x)) from
        funext fun x => (projected_curvature_deriv θ ψ x).deriv]
    have h₁ : Differentiable ℝ (fun _ : ℝ => -θ) := differentiable_const _
    have h₂ : Differentiable ℝ (fun _ : ℝ => (3:ℝ)) := differentiable_const _
    exact hk.mul (h₁.sub (h₂.mul htan))
  have kLip := abs_change_of_deriv hk (projected_curvature_deriv_le hθ hψ)
  have k'Lip := abs_change_of_deriv hk' (projected_curvature_second_le hθ hψ)
  have hA (a : ℝ) := weighted_response_bound (C₀ := 64/27) (f := fun u => k (a+u)) mρ ms
    (hk.continuous.measurable.comp (measurable_const.add measurable_id)) hi hj
    (by norm_num : 0 ≤ (10:ℝ))
    (by simpa only [k, add_zero, abs_of_pos (projected_curvature_pos θ ψ a)]
        using projected_curvature_le hθ hψ a)
    (fun u => by simpa only [add_zero, add_sub_cancel_left] using kLip (a+u) a) ht
  have hd (u : ℝ) : HasDerivAt (fun x => k (z+x) - k (v+x))
      (deriv k (z+u)-deriv k (v+u)) u := by
    have hz : HasDerivAt (fun x => k (z+x)) (deriv k (z+u)) u := by
      simpa only [id_eq, mul_one, Function.comp_def]
        using (hk (z+u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add z)
    have hv : HasDerivAt (fun x => k (v+x)) (deriv k (v+u)) u := by
      simpa only [id_eq, mul_one, Function.comp_def]
        using (hk (v+u)).hasDerivAt.comp u ((hasDerivAt_id u).const_add v)
    exact hz.sub hv
  have hLip (u : ℝ) : |(k (z+u)-k (v+u))-(k (z+0)-k (v+0))| ≤ (46*|z-v|)*|u| := by
    have hh := abs_change_of_deriv (fun x => (hd x).differentiableAt)
      (fun x => by rw [(hd x).deriv]; simpa only [add_sub_add_right_eq_sub] using k'Lip (z+x) (v+x)) u 0
    simpa only [sub_zero] using hh
  have hB := weighted_response_bound (f := fun u => k (z+u)-k (v+u)) mρ ms
    ((hk.continuous.measurable.comp (measurable_const.add measurable_id)).sub
      (hk.continuous.measurable.comp (measurable_const.add measurable_id))) hi hj
    (by positivity : 0 ≤ 46*|z-v|)
    (by simpa only [add_zero] using kLip z v) hLip ht
  refine ⟨(hA z).2, ?_⟩
  unfold projectedResponse
  rw [← integral_sub (hA z).1 (hA v).1]
  simp_rw [← mul_sub]
  calc
    _ ≤ (10*|z-v|)*|∫ x, ρ x*s x ∂P| +(46*|z-v|)*(∫ x, |ρ x| *s x^2 ∂P) := hB.2
    _ = _ := by ring

end
end V8.RealModel
