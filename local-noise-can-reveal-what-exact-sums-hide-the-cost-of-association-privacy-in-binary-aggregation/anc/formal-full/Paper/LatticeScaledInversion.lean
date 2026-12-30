import Paper.LatticeFourierInversion
import Paper.LatticeDominatedInversion

set_option autoImplicit false

namespace Paper

open MeasureTheory intervalIntegral

noncomputable def finiteLatticeCharacteristic {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d s : ℝ) : ℂ :=
  ∑ i, (p i : ℂ) * Complex.exp (((s*(a+d*(X i : ℝ))) : ℝ)*Complex.I)

theorem finiteLattice_inversion_scaled {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d : ℝ) (hd : 0 < d) (k : ℤ) :
    (∫ s : ℝ in -(Real.pi/d)..Real.pi/d,
      finiteLatticeCharacteristic p X a d s *
        Complex.exp (-(((s*(a+d*(k : ℝ))) : ℝ) : ℂ)*Complex.I)) =
      ((2*(Real.pi : ℂ))/d) * (∑ i, if X i = k then (p i : ℂ) else 0) := by
  let f (t : ℝ) := ∑ i, (p i : ℂ) * Complex.exp ((t : ℂ) * (((X i-k : ℤ) : ℂ)*Complex.I))
  have h (s : ℝ) : finiteLatticeCharacteristic p X a d s *
      Complex.exp (-(((s*(a+d*(k : ℝ))) : ℝ) : ℂ)*Complex.I) = f (s*d) := by
    unfold finiteLatticeCharacteristic f
    rw [Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro i _
    rw [mul_assoc, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  simp_rw [h]
  rw [intervalIntegral.integral_comp_mul_right f hd.ne']
  rw [show -(Real.pi/d)*d = -Real.pi by field_simp,
    show Real.pi/d*d = Real.pi by field_simp]
  rw [show (∫ s : ℝ in -Real.pi..Real.pi, f s) = _ from finite_lattice_mass_fourier_inversion p X k]
  simp only [Complex.real_smul]
  push_cast
  ring

end Paper

