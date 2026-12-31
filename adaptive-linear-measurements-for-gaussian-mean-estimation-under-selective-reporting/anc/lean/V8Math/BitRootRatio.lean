import V8Math.BitRoots

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem unit_gaussian_pdf (μ x : ℝ) : gaussianPDFReal μ 1 x = phi (x-μ) := by
  simp [gaussianPDFReal_def,phi_eq]

theorem unit_gaussian_deriv (μ x : ℝ) : HasDerivAt (gaussianPDFReal μ 1)
    ((μ-x)*gaussianPDFReal μ 1 x) x := by
  rw [show gaussianPDFReal μ 1 = fun z => phi (z-μ) from funext (unit_gaussian_pdf μ)]
  have h := (dphi (x-μ)).comp x ((hasDerivAt_id' x).sub_const μ)
  rw [show (μ-x)*phi (x-μ) = -((x-μ)*phi (x-μ))*1 by ring]
  exact h

namespace PrivateBit

theorem dK (l x : ℝ) :
    HasDerivAt (K l) ((-0.59-x)*K l x + 0.41*(1.5*gaussianPDFReal (-1) 1 x)) x := by
  unfold K
  convert ((unit_gaussian_deriv (-0.59) x).div_const (2*l)).sub
    ((unit_gaussian_deriv (-1) x).const_mul 1.5) using 1
  ring

theorem dJ (x : ℝ) :
    HasDerivAt J ((0.661-x)*J x - 0.339*(gaussianPDFReal 1 1 x/2)) x := by
  unfold J
  convert ((unit_gaussian_deriv 0.661 x).const_mul 1.5).sub
    ((unit_gaussian_deriv 1 x).div_const 2) using 1
  ring

theorem dLogK {l x : ℝ} (hl : 0 < l) (hx : r l < x) :
    HasDerivAt (fun z => Real.log (K l z))
      ((-0.59-x)+0.41/(Real.exp (0.41*(x-r l))-1)) x := by
  have hd := (dK l x).log ((K_pos hl).mpr hx).ne'
  have hn : 0 < Real.exp (0.41*(x-r l))-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (sub_pos.mpr hx)))
  have hp := gaussianPDFReal_pos (-1) 1 x one_ne_zero
  convert hd using 1
  rw [K_factor hl]
  field_simp

theorem dLogJ {x : ℝ} (hx : x < s) :
    HasDerivAt (fun z => Real.log (J z))
      ((0.661-x)-0.339/(Real.exp (0.339*(s-x))-1)) x := by
  have hd := (dJ x).log (J_pos.mpr hx).ne'
  have hn : 0 < Real.exp (0.339*(s-x))-1 :=
    sub_pos.mpr (Real.one_lt_exp_iff.mpr (mul_pos (by norm_num) (sub_pos.mpr hx)))
  have hp := gaussianPDFReal_pos 1 1 x one_ne_zero
  convert hd using 1
  rw [J_factor]
  field_simp

theorem dLogRatio {l x : ℝ} (hl : 0 < l) (hx : x ∈ Ioo (r l) s) :
    HasDerivAt (fun z => Real.log (K l z/J z))
      (-1.251+0.41/(Real.exp (0.41*(x-r l))-1)+0.339/(Real.exp (0.339*(s-x))-1)) x := by
  have h := (dLogK hl hx.1).sub (dLogJ hx.2)
  have he : (fun z => Real.log (K l z/J z)) =ᶠ[nhds x]
      (fun z => Real.log (K l z) - Real.log (J z)) := by
    filter_upwards [isOpen_Ioo.mem_nhds hx] with z hz
    exact Real.log_div ((K_pos hl).mpr hz.1).ne' (J_pos.mpr hz.2).ne'
  apply HasDerivAt.congr_of_eventuallyEq _ he
  convert h using 1
  ring

theorem ratio_rising {l : ℝ} (hl : 1 ≤ l) :
    StrictMonoOn (fun z => K l z/J z) (Ioo (r l) s) := by
  have hp : 0 < l := by linarith
  have hh : StrictMonoOn (fun z => Real.log (K l z/J z)) (Ioo (r l) s) := by
    apply strictMonoOn_of_hasDerivWithinAt_pos (convex_Ioo _ _)
      (fun x hx => (dLogRatio hp hx).continuousAt.continuousWithinAt)
      (fun x hx => (dLogRatio hp (interior_subset hx)).hasDerivWithinAt)
    exact fun x hx => crossed_slope (r_low hl) s_range.2 (interior_subset hx)
  intro x hx y hy hxy
  exact (Real.log_lt_log_iff (div_pos ((K_pos hp).mpr hx.1) (J_pos.mpr hx.2))
    (div_pos ((K_pos hp).mpr hy.1) (J_pos.mpr hy.2))).mp (hh hx hy hxy)

end PrivateBit

end
end V8.RealModel
