import Paper.GaussianSupportingPolynomial
import Paper.HermiteMomentBasis

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Polynomial
open scoped BigOperators Polynomial RealInnerProductSpace

/-- Exposing the maximizing Gaussian curve point fixes its threshold weight,
and the centered supporting polynomial has zero unnormalized weighted mean. -/
theorem exists_gaussianThreshold_of_greatest {k : ℕ} {R m : ℝ} (hR : 1 ≤ R)
    (hm : IsGreatest (momentCurveGains (gaussianMomentBody k R)) m) :
    ∃ A : ℝ[X], A ≠ 0 ∧ A.natDegree ≤ k ∧
      (∫ x, A.eval x*gaussianThresholdWeight R A x ∂standardGaussian) = 0 ∧
      (∀ j : Fin k,
        (∫ x, (realHermitePolynomial (j.val+1)).eval x*gaussianThresholdWeight R A x ∂standardGaussian) /
          (∫ x, gaussianThresholdWeight R A x ∂standardGaussian) = m^(j.val+1)) ∧
      ∀ w : Lp ℝ 2 standardGaussian, w ∈ l2WeightBox standardGaussian R →
        l2MomentVector standardGaussian (fun j : Fin k => gaussianHermiteL2 (j.val+1)) w =
          hermiteMomentCurve k m →
        (fun x => w x) =ᵐ[standardGaussian] gaussianThresholdWeight R A := by
  obtain ⟨l,hl,hSupp⟩ := capacity_supporting_functional hR hm
  have hl₀ : l ≠ 0 := by
    intro he
    simp [he] at hl
  let b := compactSupport (gaussianMomentBody k R) l
  let A := gaussianSupportPolynomial l b
  let f := fun j : Fin k => gaussianHermiteL2 (j.val+1)
  let g := l2LinearObservable f l
  have huniq (w : Lp ℝ 2 standardGaussian) (hw : w ∈ l2WeightBox standardGaussian R)
      (hval : l2MomentVector standardGaussian f w = hermiteMomentCurve k m) :
      (fun x => w x) =ᵐ[standardGaussian] gaussianThresholdWeight R A := by
    apply support_weight_eq_gaussianThresholdWeight hR hl₀ hw
    rw [hval,hSupp]
  obtain ⟨w,hw,hval⟩ := hm.1.2
  have hval' : l (l2MomentVector standardGaussian f w) = b := by
    rw [hval,hSupp]
  rw [dual_l2MomentVector] at hval'
  have h₀ : ⟪g,w⟫-b*⟪constL2 standardGaussian 1,w⟫ = 0 :=
    sub_eq_zero.mpr ((div_eq_iff (zero_lt_one.trans_le
      (l2_weight_denominator_ge_one standardGaussian hw)).ne').mp hval')
  have hRep := huniq w hw hval
  refine ⟨A,gaussianSupportPolynomial_ne_zero hl₀ b,gaussianSupportPolynomial_degree_le l b,?_,?_,huniq⟩
  · have he : (fun x => A.eval x*gaussianThresholdWeight R A x) =ᵐ[standardGaussian]
        fun x => (g x-b)*w x := by
      filter_upwards [hermiteObservable_sub_eq_supportPolynomial_ae l b,hRep] with x hx hy
      rw [hy,hx]
    rw [integral_congr_ae he,l2_weighted_shift_integral,h₀]
  · intro j
    have h := l2MomentVector_eq_integrals f w j
    rw [hval] at h
    have he : (fun x => f j x*w x) =ᵐ[standardGaussian]
        fun x => (realHermitePolynomial (j.val+1)).eval x*gaussianThresholdWeight R A x := by
      filter_upwards [gaussianHermiteL2_ae (j.val+1),hRep] with x hx hy
      rw [show f j x = _ from hx,hy]
    rw [integral_congr_ae he,integral_congr_ae hRep] at h
    exact h.symm

end Paper

