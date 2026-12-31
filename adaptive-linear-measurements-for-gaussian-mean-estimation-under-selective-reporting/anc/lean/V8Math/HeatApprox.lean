import V8Math.FrameSmooth
import Mathlib.Geometry.Manifold.SmoothApprox

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology ContDiff

theorem compact_bound {f : ℝ → ℝ} (hc : Continuous f) (hs : HasCompactSupport f) :
    UniformBound f := by
  obtain ⟨M,hM⟩ := hs.exists_bound_of_continuous hc
  exact ⟨M,(norm_nonneg _).trans (hM 0),hM⟩

theorem smooth_heat_datum {f : ℝ → ℝ} (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x)
    {δ R : ℝ} (hδ : 0 < δ) (hR : 0 < R) :
    ∃ u : HeatDatum, (∀ x, u.f x ≤ f x+3*δ) ∧ ∀ x, |x| ≤ R → f x ≤ u.f x := by
  let b : ContDiffBump (0:ℝ) := ⟨R,R+1,hR,by linarith⟩
  let v := fun x => b x * f x
  have hv : Continuous v := b.continuous.mul hc
  have hs : HasCompactSupport v := b.hasCompactSupport.mul_right
  obtain ⟨g,hg,he,hsg⟩ := hv.exists_contDiff_approx ⊤ (ε := fun _ => δ)
    continuous_const (fun _ => hδ)
  have hg0 := hs.mono hsg
  have h1 := contDiff_infty_iff_deriv.mp hg
  have h2 := contDiff_infty_iff_deriv.mp h1.2
  have bounds (x) : v x-δ ≤ g x ∧ g x ≤ v x+δ := by
    have h := he x
    rw [Real.dist_eq,abs_lt] at h
    constructor <;> linarith
  let u : HeatDatum := {
    f := fun x => g x + 2*δ
    d := deriv g
    e := deriv (deriv g)
    fc := hg.continuous.add continuous_const
    dc := h1.2.continuous
    ec := h2.2.continuous
    fd := fun x => (h1.1 x).hasDerivAt.add_const _
    dd := fun x => (h2.1 x).hasDerivAt
    fb := (compact_bound hg.continuous hg0).add (UniformBound.const _)
    db := compact_bound h1.2.continuous hg0.deriv
    eb := compact_bound h2.2.continuous hg0.deriv.deriv
    m := δ
    mp := hδ
    lower := fun x => by
      have hv0 : 0 ≤ v x := mul_nonneg b.nonneg (h0 _)
      linarith only [hv0,(bounds x).1] }
  refine ⟨u,fun x => ?_,fun x hx => ?_⟩
  · have hi : v x ≤ f x := mul_le_of_le_one_left (h0 _) b.le_one
    change g x+2*δ ≤ f x+3*δ
    linarith only [hi,(bounds x).2]
  · have hbx := b.one_of_mem_closedBall (x := x) (by
      rw [Metric.mem_closedBall,dist_zero_right,Real.norm_eq_abs];exact hx)
    have hi : v x = f x := by rw [show v x = b x*f x from rfl,hbx,one_mul]
    change f x ≤ g x+2*δ
    linarith only [hi,(bounds x).1,hδ]

theorem heat_approximation {f : ℝ → ℝ} (hc : Continuous f) (h0 : ∀ x, 0 ≤ f x) :
    ∃ u : ℕ → HeatDatum, (∀ n x, (u n).f x ≤ f x+3) ∧
      ∀ x, Tendsto (fun n => (u n).f x) atTop (𝓝 (f x)) := by
  have h (n : ℕ) := smooth_heat_datum hc h0
    (by positivity : (0:ℝ) < 1/((n:ℝ)+1)) (by positivity : (0:ℝ) < (n:ℝ)+1)
  choose u hu hl using h
  refine ⟨u,fun n x => (hu n x).trans ?_,fun x => ?_⟩
  · have he : 1/((n:ℝ)+1) ≤ 1 := (div_le_one (by positivity)).mpr (by simp)
    linarith
  · have he : Tendsto (fun n : ℕ => f x+3*(1/((n:ℝ)+1))) atTop (𝓝 (f x)) := by
      simpa using (tendsto_const_nhds (x := f x)).add
        (tendsto_one_div_add_atTop_nhds_zero_nat.const_mul (3:ℝ))
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds he ?_
      (Eventually.of_forall fun n => hu n x)
    filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop |x|)] with n hn
    exact hl n x (by linarith)

end
end V8.RealModel
