import V8Math.TensorFock
import V8Math.SumExpansion

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f : ℝ → ℂ} {j k : ℕ}

def unitFock := fockExponential (fun _ : Unit => 0)

theorem unitFock_ae : (fun z => unitFock z) =ᵐ[complexRows Unit] fun _ => 1 := by
  filter_upwards [(planeExponential_lp (fun _ : Unit => 0)).coeFn_toLp] with z hz
  simp only [unitFock,fockExponential,hz,planeExponential]
  simp

theorem unitFock_norm : ‖unitFock‖^2 = 1 := by
  rw [← complexLp_energy]
  have he : (fun z => ‖unitFock z‖^2) =ᵐ[complexRows Unit] (fun _ => (1:ℝ)) := by
    filter_upwards [unitFock_ae] with z hz
    simp [hz]
  rw [integral_congr_ae he,integral_const,probReal_univ,one_smul]

theorem fraction_rotation (hj : 0 < j) (hk : j ≤ k) :
    (√((j:ℝ)/k))^2 + (√(1-(j:ℝ)/k))^2 = 1 := by
  have h := partialFraction hj hk
  rw [Real.sq_sqrt h.1,Real.sq_sqrt (sub_nonneg.mpr h.2)]
  ring

def partialFock (k j : ℕ) (hf : MemLp f 2 standardG) : FockL2 Unit :=
  if h : 0 < j ∧ j ≤ k then
    tensorFock h.1 (smoothC_lp (fraction_rotation h.1 h.2) hf)
  else unitFock

theorem partialFock_ae (hk : j ≤ k) (hf : MemLp f 2 standardG) :
    (fun z => partialFock k j hf z) =ᵐ[complexRows Unit]
      fun z => (scalarTransform f (z ()/(√(k:ℝ):ℂ)))^j := by
  by_cases hj : 0 < j
  · rw [partialFock,dite_eq_left ⟨hj,hk⟩]
    refine (tensorFock_ae _ _).trans (ae_of_all _ fun z => ?_)
    dsimp only
    rw [scalarTransform_smooth (fraction_rotation hj hk) hf]
    have hpos : 0 < k := hj.trans_le hk
    have he : (↑(√((j:ℝ)/k)):ℂ)*(z ()/(√(j:ℝ):ℂ)) = z ()/(√(k:ℝ):ℂ) := by
      rw [Real.sqrt_div (by positivity),Complex.ofReal_div]
      have h0 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by positivity :
        0 < (j:ℝ))).ne'
      have h1 := Complex.ofReal_ne_zero.mpr (Real.sqrt_pos_of_pos (by positivity :
        0 < (k:ℝ))).ne'
      field_simp
    rw [he]
  · have h0 : j = 0 := by omega
    simpa [partialFock,h0] using unitFock_ae

theorem partialFock_centered (hj : 0 < j) (hk : j ≤ k) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    inner ℂ unitFock (partialFock k j hf) = 0 := by
  rw [partialFock,dite_eq_left ⟨hj,hk⟩,unitFock,tensorFock_mean,
    smoothC_mean (fraction_rotation hj hk) hf,hm,zero_pow hj.ne']

def avgMagnitude (f : ℝ → ℂ) (x : ℝ) :=
  √(∫ y, ‖smoothC (√x) (√(1-x)) f y‖^2 ∂standardG)

theorem partialFock_bound (hj : 0 < j) (hk : j ≤ k) (hf : MemLp f 2 standardG) :
    ‖partialFock k j hf‖ ≤ avgMagnitude f ((j:ℝ)/k)^j := by
  rw [partialFock,dite_eq_left ⟨hj,hk⟩]
  exact tensorFock_bound _ _

end
end V8.RealModel
