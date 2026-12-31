import V8Math.QuadSections

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadU (j : ℕ) (s x y : ℝ) :=
  let g := x-quadH
  let h := x+quadH
  2^j*(quadC+quadD s)*oddGaussianTail g+
    2*(quadC*quadSpan j (-1/quadH) (h/quadH) g h +
       quadD s*quadSpan j (-1/quadH) (h/quadH) g y)

theorem quad_slice {j : ℕ} (hj : j = 1 ∨ j = 2) (s : ℝ) {x y : ℝ}
    (hx : 0 ≤ x-quadH) (hl : x-quadH ≤ y) (hh : y ≤ x+quadH) :
    (∫ d, quadProfile x d^j*quadDensity s y d ∂standardG) = quadU j s x y := by
  have hi := quad_slice_int j s x y
  have hm (d : ℝ) (hd : d ∈ Ioc (x-quadH) y) : quadDensity s y d = quadC+quadD s := by
    rw [quadDensity,abs_of_nonneg (hx.trans hd.1.le),ite_eq_left hd.2]
  have hn (d : ℝ) (hd : d ∈ Ioc y (x+quadH)) : quadDensity s y d = quadC := by
    rw [quadDensity,ite_eq_right (not_le.mpr (hd.1.trans_le (le_abs_self d)))]
  change (∫ d, quadSlice j s x y d ∂standardG) = _
  rw [quad_slice_even,quad_break hi hx,quad_break hi hl,quad_break hi hh,
      quad_slice_mid hj hx hl le_rfl hh hm,quad_slice_mid hj (hx.trans hl) hh hl le_rfl hn,
      quad_slice_last hj ((hx.trans hl).trans hh),mul_add,quad_slice_first hl hx,quadU]
  dsimp only [quadSpan];ring

def quadM0 (x y : ℝ) := Q x-Q y
def quadM1 (x y : ℝ) := phi x-phi y
def quadM2 (x y : ℝ) := quadM0 x y+x*phi x-y*phi y
def quadMix (m : ℝ → ℝ → ℝ) (s x y : ℝ) :=
  quadC*m (x-quadH) (x+quadH)+quadD s*m (x-quadH) y

theorem quad_U_first (s x y : ℝ) :
    quadU 1 s x y = 2*(quadC+quadD s)*oddGaussianTail (x-quadH) +
      2*((x+quadH)*quadMix quadM0 s x y - quadMix quadM1 s x y)/quadH := by
  simp only [quadU,quadSpan,quadTail,quadMom,ite_true,quadMix,quadM0,quadM1];ring

theorem quad_U_second (s x y : ℝ) :
    quadU 2 s x y = 4*(quadC+quadD s)*oddGaussianTail (x-quadH) +
      2*((x+quadH)^2*quadMix quadM0 s x y - 2*(x+quadH)*quadMix quadM1 s x y +
        quadMix quadM2 s x y)/quadH^2 := by
  simp only [quadU,quadSpan,quadTail,quadMom,show (2:ℕ) ≠ 1 by decide,ite_false,quadMix,
    quadM2,quadM0,quadM1];ring

end
end V8.RealModel
