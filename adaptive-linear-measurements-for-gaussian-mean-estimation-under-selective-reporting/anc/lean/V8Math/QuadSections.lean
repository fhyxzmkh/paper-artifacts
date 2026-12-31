import V8Math.QuadRotate

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem quad_density_meas (s y : ℝ) : Measurable (quadDensity s y) :=
  Measurable.ite (measurableSet_le continuous_id'.abs.measurable measurable_const)
    measurable_const measurable_const

def quadSlice (j : ℕ) (s x y d : ℝ) := quadProfile x d^j * quadDensity s y d

theorem quad_slice_int (j : ℕ) (s x y : ℝ) : Integrable (quadSlice j s x y) standardG := by
  have hu : UniformBound (fun d => quadProfile x d^j) :=
    ⟨2^j,by positivity,fun d => by
      rw [abs_pow];exact pow_le_pow_left₀ (abs_nonneg _) (quad_profile_bound x d) j⟩
  have hi := hu.mul_integrable ((quad_profile_meas x).pow_const _) (quad_density_int s y)
  simp only [mul_comm (quadDensity s y _)] at hi
  exact hi

theorem quad_slice_even (j : ℕ) (s x y : ℝ) :
    (∫ d, quadSlice j s x y d ∂standardG) = 2*(∫ d in Ioi 0, quadSlice j s x y d ∂standardG) :=
  quad_even (((quad_profile_meas x).pow_const _).mul (quad_density_meas s y))
    (quad_slice_int j s x y) (fun d => by simp [quadSlice,quadProfile,quad_density_even])

theorem quad_mass {x : ℝ} (hx : 0 ≤ x) : 2*standardG.real (Ioc 0 x) = oddGaussianTail x := by
  have hi := quad_break (integrable_const (μ := standardG) (1:ℝ)) hx
  simp only [setIntegral_const,smul_eq_mul,mul_one,real_tail,sub_zero] at hi
  have hz := standardG_tail_symmetry 0
  rw [neg_zero] at hz
  rw [oddGaussianTail,standardG_tail_symmetry]
  linarith

variable {s x y : ℝ} {j : ℕ}

theorem quad_slice_first (h : x-quadH ≤ y) (hx : 0 ≤ x-quadH) :
    2*(∫ d in Ioc 0 (x-quadH), quadSlice j s x y d ∂standardG) =
      2^j*(quadC+quadD s)*oddGaussianTail (x-quadH) := by
  have he := quad_scale (S := Ioc 0 (x-quadH)) (f := quadSlice j s x y)
    (g := fun _ => (2:ℝ)^j) (c := quadC+quadD s) measurableSet_Ioc (by
      intro d hd _
      rw [quadSlice,quad_profile_first hd.1.le hd.2,quadDensity,abs_of_pos hd.1,
        ite_eq_left (hd.2.trans h)])
  rw [he,setIntegral_const,smul_eq_mul,← quad_mass hx];ring

theorem quad_slice_mid (hj : j = 1 ∨ j = 2) {a b c : ℝ} (ha : 0 ≤ a) (hab : a ≤ b)
    (hl : x-quadH ≤ a) (hh : b ≤ x+quadH)
    (hw : ∀ d ∈ Ioc a b, quadDensity s y d = c) :
    (∫ d in Ioc a b, quadSlice j s x y d ∂standardG) =
      quadSpan j (-1/quadH) ((x+quadH)/quadH) a b*c := by
  rw [← quad_span hj _ _ hab]
  apply quad_scale measurableSet_Ioc
  intro d hd _
  rw [quadSlice,quad_profile_mid (ha.trans hd.1.le) (hl.trans hd.1.le) (hd.2.trans hh),hw d hd]

theorem quad_slice_last (hj : j = 1 ∨ j = 2) (hx : 0 ≤ x+quadH) :
    (∫ d in Ioi (x+quadH), quadSlice j s x y d ∂standardG) = 0 := by
  have he : (∫ d in Ioi (x+quadH), quadSlice j s x y d ∂standardG) =
      ∫ _ in Ioi (x+quadH), (0:ℝ) ∂standardG := by
    apply setIntegral_congr_ae measurableSet_Ioi
    filter_upwards with d
    intro hd
    rw [quadSlice,quad_profile_last (hx.trans (le_of_lt hd)) (le_of_lt hd)]
    rcases hj with h|h <;> simp [h]
  rw [he,integral_zero]

end
end V8.RealModel
