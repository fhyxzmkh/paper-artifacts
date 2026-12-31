import V8Math.GaussianScore
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

theorem Q_limit : Tendsto Q atTop (𝓝 0) := by
  refine squeeze_zero' (Eventually.of_forall fun x => (Q_pos x).le) ?_ phi_limit
  filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
  exact (le_mul_of_one_le_left (Q_pos x).le hx).trans (mills x)

private theorem residual_limit {r : ℝ → ℝ} (hr : ∀ x ≥ 1, r x ∈ Icc (0:ℝ) 1) :
    Tendsto (fun x => phi x * r x - Q x) atTop (𝓝 0) := by
  have h : Tendsto (fun x => phi x * r x) atTop (𝓝 0) := by
    apply squeeze_zero' _ _ phi_limit
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact mul_nonneg (phi_pos x).le (hr x hx).1
    · filter_upwards [eventually_ge_atTop (1:ℝ)] with x hx
      exact mul_le_of_le_one_right (phi_pos x).le (hr x hx).2
  simpa using h.sub Q_limit

theorem mills_lower (x : ℝ) :
    phi x * (x/(x^2+1)) ≤ Q x := by
  let r (z : ℝ) := z/(z^2+1)
  let f (z : ℝ) := phi z * r z - Q z
  let d (z : ℝ) := 2 * phi z / (z^2+1)^2
  have hd (z : ℝ) : HasDerivAt f (d z) z := by
    have hz : 0 < z^2+1 := by positivity
    have dz := (hasDerivAt_id' z).div (((hasDerivAt_id' z).pow 2).add_const 1) hz.ne'
    unfold d f r
    convert ((dphi z).mul dz).sub (dQ z) using 1
    norm_num
    field_simp
    ring
  have hf : Monotone f := monotone_of_hasDerivAt_nonneg hd fun z =>
    div_nonneg (mul_nonneg (by norm_num) (phi_pos z).le) (sq_nonneg _)
  have hlim : Tendsto f atTop (𝓝 0) := by
    apply residual_limit (r:=r)
    intro z hz
    unfold r
    exact ⟨div_nonneg (by linarith) (by positivity),
      (div_le_one (by positivity)).mpr (by nlinarith)⟩
  have h : f x ≤ 0 := ge_of_tendsto hlim ((eventually_ge_atTop x).mono fun _ h => hf h)
  exact sub_nonpos.mp h

theorem mills_upper {x : ℝ} (hx : 0 < x) :
    Q x ≤ phi x * ((x^2+2)/(x*(x^2+3))) := by
  let r (z : ℝ) := (z^2+2)/(z*(z^2+3))
  let f (z : ℝ) := phi z * r z - Q z
  let d (z : ℝ) := -6 * phi z / (z*(z^2+3))^2
  have hd (z : ℝ) (hz : 0 < z) : HasDerivAt f (d z) z := by
    have hn : 0 < z*(z^2+3) := by positivity
    have ds := (hasDerivAt_id' z).pow 2
    have dz := (ds.add_const 2).div ((hasDerivAt_id' z).mul (ds.add_const 3)) hn.ne'
    unfold d f r
    convert ((dphi z).mul dz).sub (dQ z) using 1
    norm_num
    field_simp
    ring
  have hf : AntitoneOn f (Ioi 0) := by
    apply antitoneOn_of_hasDerivWithinAt_nonpos (f':=d) (convex_Ioi (0:ℝ))
      (fun z hz => (hd z hz).continuousAt.continuousWithinAt)
      (fun z hz => (hd z (interior_subset hz)).hasDerivWithinAt)
    intro z _
    exact div_nonpos_of_nonpos_of_nonneg
      (mul_nonpos_of_nonpos_of_nonneg (by norm_num) (phi_pos z).le) (sq_nonneg _)
  have hlim : Tendsto f atTop (𝓝 0) := by
    apply residual_limit (r:=r)
    intro z hz
    have h : 0 < z := by linarith
    unfold r
    exact ⟨by positivity,(div_le_one (by positivity)).mpr
      ((by linarith : z^2+2 ≤ z^2+3).trans (le_mul_of_one_le_left (by positivity) hz))⟩
  have h : 0 ≤ f x := le_of_tendsto hlim
    ((eventually_ge_atTop x).mono fun _ h => hf hx (hx.trans_le h) h)
  exact sub_nonneg.mp h

/-- A rational tail certificate. k is a nonnegative integer close to x²/2.
    The tangent inequality for exp keeps the entire final check rational. -/
theorem tail_certificate (x : ℝ) (k : ℕ) (hx : 0 ≤ x) (hk : 0 ≤ (k:ℝ) - x^2/2 + 1) :
    0.39 * (((k:ℝ)-x^2/2+1)/2.72^k) * (x/(x^2+1)) ≤ Q x := by
  have ha : (0.39:ℝ) ≤ (Real.sqrt (2*π))⁻¹ := by
    have hh : Real.sqrt (2*π) ≤ 2.55 := by
      rw [Real.sqrt_le_iff]
      constructor <;> linarith [Real.pi_lt_d2]
    rw [← one_div,le_div_iff₀ (by positivity)]
    linarith
  have hb : ((k:ℝ)-x^2/2+1)/2.72^k ≤ Real.exp (-x^2/2) := by
    rw [div_le_iff₀ (by positivity)]
    apply (Real.add_one_le_exp _).trans
    rw [show (k:ℝ)-x^2/2 = -x^2/2 + (k:ℝ)*1 by ring, Real.exp_add, Real.exp_natCast_mul]
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (Real.exp_pos _).le (by linarith [Real.exp_one_lt_d9]) _)
      (Real.exp_pos _).le
  apply le_trans _ (mills_lower x)
  rw [phi_eq]
  apply mul_le_mul_of_nonneg_right _ (by positivity)
  exact mul_le_mul ha hb (by positivity) (by positivity)

theorem H_site : 2.55 ≤ H 2.25 := by
  have h := mills_upper (by norm_num : (0:ℝ) < 2.25)
  rw [H,le_div_iff₀ (Q_pos _)]
  norm_num at h
  linarith [phi_pos 2.25]

theorem Q_sites :
    10 ≤ 1000000 * Q 4.25 ∧ 12 ≤ 1000000 * Q 4.19 ∧
    25 ≤ 1000000 * Q 3.99 ∧ 200 ≤ 1000000 * Q 3.5 := by
  have h₁ := tail_certificate 4.25 9 (by norm_num) (by norm_num)
  have h₂ := tail_certificate 4.19 9 (by norm_num) (by norm_num)
  have h₃ := tail_certificate 3.99 8 (by norm_num) (by norm_num)
  have h₄ := tail_certificate 3.5 6 (by norm_num) (by norm_num)
  norm_num at h₁ h₂ h₃ h₄
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

theorem log3_bound : (Real.log 3 / 2)^2 ≤ 0.55^2 :=
  pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by norm_num)) (by norm_num))
    (by linarith [Real.log_three_lt_d9]) _

end
end V8.RealModel
