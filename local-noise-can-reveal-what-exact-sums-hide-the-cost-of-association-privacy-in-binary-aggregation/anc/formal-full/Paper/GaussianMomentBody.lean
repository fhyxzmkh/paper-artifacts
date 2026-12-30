import Paper.HermiteProfileLimit
import Paper.MomentInterior
import Paper.MomentCurve
import Paper.L2WeightRepresentation
import Paper.NormalTools

set_option autoImplicit false

namespace Paper

open MeasureTheory Set Polynomial ProbabilityTheory
open scoped BigOperators Polynomial RealInnerProductSpace

theorem hermiteEval_eq_realHermitePolynomial (j : ℕ) (x : ℝ) :
    hermiteEval j x = (realHermitePolynomial j).eval x := by
  rw [hermiteEval,Polynomial.aeval_def,Polynomial.eval₂_eq_eval_map]
  rfl

theorem realHermitePolynomial_memLp_standardGaussian (j : ℕ) :
    MemLp (fun x => (realHermitePolynomial j).eval x) 2 standardGaussian := by
  have h := hermiteEval_memLp_gaussian j 0 1
  rw [show hermiteEval j = (fun x => (realHermitePolynomial j).eval x) from
    funext (hermiteEval_eq_realHermitePolynomial j)] at h
  exact h

noncomputable def gaussianHermiteL2 (j : ℕ) : Lp ℝ 2 standardGaussian :=
  (realHermitePolynomial_memLp_standardGaussian j).toLp _

theorem gaussianHermiteL2_ae (j : ℕ) :
    (fun x => gaussianHermiteL2 j x) =ᵐ[standardGaussian] fun x => (realHermitePolynomial j).eval x :=
  (realHermitePolynomial_memLp_standardGaussian j).coeFn_toLp

noncomputable def gaussianMomentBody (k : ℕ) (R : ℝ) : Set (Fin k → ℝ) :=
  l2MomentBody standardGaussian R (fun j : Fin k => gaussianHermiteL2 (j.val+1))

noncomputable def gaussianMomentCapacity (k : ℕ) (R : ℝ) : ℝ :=
  sSup (momentCurveGains (gaussianMomentBody k R))

theorem isCompact_gaussianMomentBody (k : ℕ) (R : ℝ) : IsCompact (gaussianMomentBody k R) :=
  compact_l2MomentBody standardGaussian R _

theorem convex_gaussianMomentBody (k : ℕ) (R : ℝ) : Convex ℝ (gaussianMomentBody k R) :=
  convex_l2MomentBody standardGaussian R _

theorem gaussianMomentBody_nonempty (k : ℕ) {R : ℝ} (hR : 1 ≤ R) :
    (gaussianMomentBody k R).Nonempty :=
  l2MomentBody_nonempty standardGaussian hR _

theorem mem_gaussianMomentBody_iff {k : ℕ} {R : ℝ} (hR : 1 ≤ R) (v : Fin k → ℝ) :
    v ∈ gaussianMomentBody k R ↔
      ∃ w : ℝ → ℝ, Measurable w ∧ (∀ x, w x ∈ Icc (1 : ℝ) R) ∧
        ∀ j, v j = (∫ x, (realHermitePolynomial (j.val+1)).eval x*w x ∂standardGaussian) /
          (∫ x, w x ∂standardGaussian) := by
  unfold gaussianMomentBody
  rw [mem_l2MomentBody_iff_bounded_weight hR]
  apply exists_congr
  intro w
  have he (j : Fin k) : (∫ x, gaussianHermiteL2 (j.val+1) x*w x ∂standardGaussian) =
      ∫ x, (realHermitePolynomial (j.val+1)).eval x*w x ∂standardGaussian :=
    integral_congr_ae ((gaussianHermiteL2_ae _).mono fun x hx => congrArg (· * w x) hx)
  simp only [he]

theorem gaussianMomentVector_mem_interior {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (w : Lp ℝ 2 standardGaussian) (hw : ∀ᵐ x ∂standardGaussian, 1 < w x ∧ w x < R) :
    l2MomentVector standardGaussian (fun j : Fin k => gaussianHermiteL2 (j.val+1)) w ∈
      interior (gaussianMomentBody k R) := by
  apply l2MomentVector_mem_interior_of_strict_weight _ w hR hw
  intro l hl b
  refine l2HermiteObservable_not_constant _ (fun j => gaussianHermiteL2_ae _) l ?_ b
  intro hz
  simp [hz] at hl

theorem zero_mem_interior_gaussianMomentBody_of_centered (k : ℕ) {R : ℝ} (hR : 1 < R)
    (hmean : ∀ j : Fin k, (∫ x, (realHermitePolynomial (j.val+1)).eval x ∂standardGaussian) = 0) :
    0 ∈ interior (gaussianMomentBody k R) := by
  let c := (1+R)/2
  let w := constL2 standardGaussian c
  have hw : ∀ᵐ x ∂standardGaussian, 1 < w x ∧ w x < R := by
    filter_upwards [coe_constL2 standardGaussian c] with x hx
    change 1 < constL2 standardGaussian c x ∧ constL2 standardGaussian c x < R
    rw [hx]
    unfold c
    constructor <;> linarith
  have he : l2MomentVector standardGaussian (fun j : Fin k => gaussianHermiteL2 (j.val+1)) w = 0 := by
    funext j
    rw [l2MomentVector_eq_integrals]
    have hn : (∫ x, gaussianHermiteL2 (j.val+1) x*w x ∂standardGaussian) = 0 := by
      have heq : (fun x => gaussianHermiteL2 (j.val+1) x*w x) =ᵐ[standardGaussian]
          fun x => c*(realHermitePolynomial (j.val+1)).eval x := by
        filter_upwards [coe_constL2 standardGaussian c,gaussianHermiteL2_ae (j.val+1)] with x hx hy
        rw [show w x = c from hx,hy,mul_comm]
      rw [integral_congr_ae heq,integral_const_mul,hmean j,mul_zero]
    rw [hn,zero_div,Pi.zero_apply]
  rw [← he]
  exact gaussianMomentVector_mem_interior hR.le w hw

theorem gaussianMomentCapacity_pos_and_isGreatest_of_centered {k : ℕ} (hk : 0 < k) {R : ℝ}
    (hR : 1 < R)
    (hmean : ∀ j : Fin k, (∫ x, (realHermitePolynomial (j.val+1)).eval x ∂standardGaussian) = 0) :
    0 < gaussianMomentCapacity k R ∧
      IsGreatest (momentCurveGains (gaussianMomentBody k R)) (gaussianMomentCapacity k R) := by
  obtain ⟨m,hm,hgreat⟩ := exists_positive_greatest_momentCurveGain hk (isCompact_gaussianMomentBody k R)
    (zero_mem_interior_gaussianMomentBody_of_centered k hR hmean)
  rw [gaussianMomentCapacity,hgreat.csSup_eq]
  exact ⟨hm,hgreat⟩

end Paper

