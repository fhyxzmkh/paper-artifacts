import Paper.GaussianMomentBody
import Paper.L2ProfileLimit

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Paper

open MeasureTheory Set Filter Topology
open scoped BigOperators RealInnerProductSpace

variable {α ι : Type*} [MeasurableSpace α] [Fintype ι] [DecidableEq ι] {μ : Measure α}

theorem l2LinearObservable_ae_eq_sum (f : ι → Lp ℝ 2 μ) (l : StrongDual ℝ (ι → ℝ)) :
    (fun x => l2LinearObservable f l x) =ᵐ[μ] fun x => ∑ j, l (Pi.single j 1)*f j x := by
  let a (j : ι) := l (Pi.single j 1)
  have he : l2LinearObservable f l = ∑ j, a j • f j := by
    unfold l2LinearObservable a
    apply Finset.sum_congr rfl
    intro j _
    apply congrArg (· • f j)
    apply congrArg l
    funext i
    by_cases h : i = j
    · subst i
      simp
    · simp [h]
  rw [he]
  have h (s : Finset ι) :
      (fun x => (∑ j ∈ s, a j • f j) x) =ᵐ[μ] fun x => ∑ j ∈ s, a j*f j x := by
    induction s using Finset.induction_on with
    | empty =>
      simp only [Finset.sum_empty]
      exact (Lp.coeFn_zero ℝ (2 : ENNReal) μ).mono fun _ hx => hx
    | insert j s hj h =>
      simp only [Finset.sum_insert hj]
      filter_upwards [Lp.coeFn_add (a j • f j) (∑ i ∈ s, a i • f i),
        Lp.coeFn_smul (a j) (f j),h] with x hy h₁ h₂
      rw [hy,Pi.add_apply,h₁,Pi.smul_apply,smul_eq_mul,h₂]
  exact h Finset.univ

theorem tendsto_discreteHermite_supportProfile {k : ℕ} {R : ℝ} (hR : 1 ≤ R) (b : ℝ)
    (l : StrongDual ℝ (Fin k → ℝ)) :
    Tendsto (fun T : ℕ => supportProfile (layerReference T) R
      (l2LinearObservable (fun j : Fin k => discreteHermiteL2 T (j.val+1)) l) b) atTop
      (𝓝 (supportProfile standardGaussian R
        (l2LinearObservable (fun j : Fin k => gaussianHermiteL2 (j.val+1)) l) b)) := by
  classical
  let a (j : Fin k) := l (Pi.single j 1)
  have H := tendsto_discrete_polynomial_supportProfile a hR b
  have heL (T : ℕ) : supportProfile (layerReference T) R
      (fun i => ∑ j, a j*discreteHermiteLayer T (j.val+1) i) b =
        supportProfile (layerReference T) R
          (l2LinearObservable (fun j : Fin k => discreteHermiteL2 T (j.val+1)) l) b := by
    apply integral_congr_ae
    have h := l2LinearObservable_ae_eq_sum (fun j : Fin k => discreteHermiteL2 T (j.val+1)) l
    filter_upwards [h] with x hx
    rw [hx]
    simp [a,discreteHermiteL2_apply]
  have heR : supportProfile standardGaussian R
    (fun x => ∑ j, a j*(realHermitePolynomial (j.val+1)).eval x) b =
      supportProfile standardGaussian R
        (l2LinearObservable (fun j : Fin k => gaussianHermiteL2 (j.val+1)) l) b := by
    apply integral_congr_ae
    have h := l2LinearObservable_ae_eq_sum (fun j : Fin k => gaussianHermiteL2 (j.val+1)) l
    have href : ∀ᵐ x ∂standardGaussian, ∀ j : Fin k,
        gaussianHermiteL2 (j.val+1) x = (realHermitePolynomial (j.val+1)).eval x :=
      ((Filter.eventually_all_finset (Finset.univ : Finset (Fin k))).mpr
        (fun j _ => gaussianHermiteL2_ae _)).mono fun _ hx j => hx j (Finset.mem_univ _)
    filter_upwards [h,href] with x hx hx'
    rw [hx]
    simp [a,hx']
  simpa only [heL,heR] using H

theorem tendsto_discreteHermite_compactSupport {k : ℕ} {R : ℝ} (hR : 1 ≤ R)
    (l : StrongDual ℝ (Fin k → ℝ)) :
    Tendsto (fun T : ℕ => compactSupport (discreteHermiteMomentBody T k R) l) atTop
      (𝓝 (compactSupport (gaussianMomentBody k R) l)) := by
  let f := fun j : Fin k => gaussianHermiteL2 (j.val+1)
  let g := fun T (j : Fin k) => discreteHermiteL2 T (j.val+1)
  have hroot : supportProfile standardGaussian R (l2LinearObservable f l)
      (compactSupport (gaussianMomentBody k R) l) = 0 :=
    supportProfile_compactSupport_l2MomentBody f hR l
  have hp := tendsto_discreteHermite_supportProfile hR (compactSupport (gaussianMomentBody k R) l) l
  rw [hroot] at hp
  exact compactSupport_layerBody_tendsto_of_profile hR f g l hp

end Paper

