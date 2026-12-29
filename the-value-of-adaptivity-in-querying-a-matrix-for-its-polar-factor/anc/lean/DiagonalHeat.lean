import Heat
import Mathlib.Analysis.Calculus.Deriv.Linear
import Mathlib.Analysis.Calculus.Deriv.Mul

open Real MeasureTheory Finset
namespace Polar
noncomputable section

variable {I : Type*} [Fintype I] [DecidableEq I]

def vary (s : ℝ) (i : I) (t : ℝ) : I → ℝ :=
  (fun _ => s) + (t-s) • Pi.single i (1:ℝ)

/-- Chain rule on the variance diagonal. The ambient map is the expected
normalized log determinant with variances allowed to vary separately. -/
theorem diagonal_derivative (Φ : (I → ℝ) → ℝ) (s : ℝ)
    (joint : DifferentiableAt ℝ Φ (fun _ => s)) (cost : I → ℝ)
    (partialD : ∀ i, HasDerivAt (fun t => Φ (vary s i t)) (cost i) s) :
    HasDerivAt (fun t => Φ (fun _ => t)) (∑ i, cost i) s := by
  let L := fderiv ℝ Φ (fun _ => s)
  have hL : HasFDerivAt Φ L (fun _ => s) := joint.hasFDerivAt
  have hi (i : I) : L (Pi.single i 1) = cost i := by
    have hv : HasDerivAt (vary s i) (Pi.single i 1) s := by
      simpa only [one_smul] using!
        ((((hasDerivAt_id' s).sub_const s).smul_const (Pi.single i (1:ℝ))).const_add
          (fun _ => s))
    have hx : HasFDerivAt Φ L (vary s i s) := by simpa [vary] using hL
    exact (hx.comp_hasDerivAt s hv).unique (partialD i)
  have hall : (∑ i : I, Pi.single i (1:ℝ)) = (fun _ => 1) := by
    ext i
    simp [Pi.single_apply]
  have hs : HasDerivAt (fun t : ℝ => fun _ : I => t) (fun _ => 1) s := by
    simpa [Pi.smul_def,smul_eq_mul] using ((hasDerivAt_id' s).smul_const (fun _ : I => (1:ℝ)))
  have hh := hL.comp_hasDerivAt s hs
  rw [show (∑ i, cost i) = L (fun _ => 1) by rw [← hall,map_sum];simp_rw [hi]]
  exact hh

theorem simultaneous_heat (Φ : (I → ℝ) → ℝ) (f g h : I → ℝ → ℝ)
    {s p M N : ℝ} (hs : 0 < s) (hp : 0 < p)
    (joint : DifferentiableAt ℝ Φ (fun _ => s))
    (slice : ∀ i t, Φ (vary s i t) = (∫ x, f i (√(t/p)*x) ∂γ)/p)
    (D : ∀ i x, HasDerivAt (f i) (g i x) x) (D' : ∀ i x, HasDerivAt (g i) (h i x) x)
    (hc : ∀ i, Continuous (h i)) (bg : ∀ i x, ‖g i x‖ ≤ M) (bh : ∀ i x, ‖h i x‖ ≤ N)
    (int : ∀ i, Integrable (fun x => f i (√(s/p)*x)) γ) :
    HasDerivAt (fun t => Φ (fun _ => t))
      (∑ i, (∫ x, h i (√(s/p)*x) ∂γ)/(2*p^2)) s := by
  apply diagonal_derivative Φ s joint
  intro i
  simp_rw [slice]
  exact normalized_heat (D i) (D' i) (hc i) (bg i) (bh i) hs hp (int i)

end
end Polar

#print axioms Polar.diagonal_derivative
#print axioms Polar.simultaneous_heat
