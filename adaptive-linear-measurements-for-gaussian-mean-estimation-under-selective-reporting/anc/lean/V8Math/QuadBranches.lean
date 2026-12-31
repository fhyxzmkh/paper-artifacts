import V8Math.QuadMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadOpen (j : ℕ) (s y r : ℝ) :=
  if j = 1 then quadP r*quadL s y-s*quadU 1 s (s*r) y
  else (quadP r)^2*quadL s y-2*s*quadP r*quadU 1 s (s*r) y+quadU 2 s (s*r) y

def quadStay (j : ℕ) (t r : ℝ) :=
  if j = 1 then gainMean r+quadSingle 1 t
  else (gainMean r)^2+2*gainMean r*quadSingle 1 t+quadSingle 2 t

theorem quad_stay {j : ℕ} (hj : j = 1 ∨ j = 2) {t : ℝ}
    (ht : |t| ≤ 0.022) (r : ℝ) :
    (∫ v, (gainMean r+millSpare t v)^j ∂quadLaw) = quadStay j t r := by
  let _ := quad_prob
  have hl : MemLp (millSpare t) 2 quadLaw := millSpare_lp (sign_shape.mill) _
  have h1 := quad_single (Or.inl rfl) ht
  simp only [pow_one] at h1
  rcases hj with h|h <;> subst j
  · simp only [pow_one,quadStay,ite_true]
    rw [integral_add (integrable_const _) (hl.integrable (by norm_num)),integral_const,
      probReal_univ,one_smul,h1]
  have h := mean_sq_center hl (-gainMean r)
  simp_rw [sub_neg_eq_add,add_comm (millSpare t _)] at h
  rw [h,h1,quad_single (Or.inr rfl) ht,quadStay,ite_eq_right (by decide)]
  ring

theorem quad_open {j : ℕ} (hj : j = 1 ∨ j = 2) {s y r : ℝ} (hs : s = 1 ∨ s = -1)
    (he : s*r = |r|) (hx : 0 ≤ |r|-quadH) (hl : |r|-quadH ≤ y) (hh : y ≤ |r|+quadH) :
    (∫ d, (quadP r-s*quadProfile |r| d)^j * quadDensity s y d ∂standardG) =
      quadOpen j s y r := by
  have hy := hx.trans hl
  have hs2 : s^2 = 1 := by rcases hs with h|h <;> simp [h]
  have hi := quad_slice_int 1 s |r| y
  have hk := quad_slice_int 2 s |r| y
  have h1 := quad_slice (Or.inl rfl) s hx hl hh
  unfold quadSlice at hi hk
  simp only [pow_one] at hi h1
  have hu (a b : ℝ) := ((quad_density_int s y).const_mul a).sub' (hi.const_mul b)
  rcases hj with h|h <;> subst j
  · have h (d : ℝ) : (quadP r-s*quadProfile |r| d)^1 * quadDensity s y d =
        quadP r * quadDensity s y d - s*(quadProfile |r| d*quadDensity s y d) := by ring
    simp_rw [h]
    rw [integral_sub ((quad_density_int _ _).const_mul _) (hi.const_mul _),
      integral_const_mul,integral_const_mul,h1,quad_density_mean s hy,
      quadOpen,ite_eq_left rfl,he]
  have h (d : ℝ) : (quadP r-s*quadProfile |r| d)^2 * quadDensity s y d =
      quadP r^2 * quadDensity s y d - (2*s*quadP r)*(quadProfile |r| d*quadDensity s y d)
      + quadProfile |r| d^2*quadDensity s y d := by
    linear_combination quadProfile |r| d^2*quadDensity s y d * hs2
  simp_rw [h]
  rw [integral_add (hu _ _) hk, integral_sub ((quad_density_int _ _).const_mul _) (hi.const_mul _),
    integral_const_mul,integral_const_mul,h1,quad_density_mean s hy,
    quad_slice (Or.inr rfl) s hx hl hh,quadOpen,ite_eq_right (by decide),he]

end
end V8.RealModel
