import V8Math.GaussianMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

def gaussD (f df : ℝ → ℝ) (x : ℝ) := df x - x*f x

structure GaussianProfile (f df : ℝ → ℝ) : Prop where
  moments : GaussianMoments f
  slopes : GaussianMoments df
  cont : Continuous f
  diff : ∀ x : ℝ, x ≠ 0 → HasDerivAt f (df x) x

variable {f df g dg : ℝ → ℝ}

theorem GaussianProfile.gaussD_moments (hf : GaussianProfile f df) :
    GaussianMoments (gaussD f df) := hf.slopes.sub (GaussianMoments.id.mul hf.moments)

theorem product_zero_deriv (hf : ContinuousAt f 0) (hg : HasDerivAt g (dg 0) 0)
    (hz : g 0 = 0) : HasDerivAt (fun x => f x*g x) (f 0*dg 0) 0 := by
  have h := (hf.tendsto.mono_left (nhdsWithin_le_nhds (s := {0}ᶜ))).mul hg.tendsto_slope_zero
  rw [hasDerivAt_iff_tendsto_slope_zero]
  simp only [zero_add,hz,mul_zero,sub_zero,smul_eq_mul] at h ⊢
  apply h.congr'
  exact Eventually.of_forall fun x => by ring

theorem GaussianProfile.gram (hf : GaussianProfile f df) (hg : GaussianProfile g dg) :
    (∫ x, gaussD f df x * gaussD g dg x ∂standardG) =
      (∫ x, f x*g x ∂standardG) + ∫ x, df x*dg x ∂standardG := by
  let F := fun x => (f x*g x)*x
  let G := fun x => f x*g x+df x*dg x-gaussD f df x*gaussD g dg x
  have hi := (hf.moments.mul hg.moments).mul GaussianMoments.id
  have hj := (hf.moments.mul hg.moments).add (hf.slopes.mul hg.slopes)
  have hk := hf.gaussD_moments.mul hg.gaussD_moments
  have hd (x : ℝ) : HasDerivAt F (x*F x+G x) x := by
    by_cases hx : x = 0
    · subst x
      have hz := product_zero_deriv (f := fun t => f t*g t) (g := fun t => t)
        (dg := fun _ => 1) (hf.cont.mul hg.cont).continuousAt (hasDerivAt_id' 0) rfl
      simpa [G,gaussD,F] using hz
    · unfold F G gaussD
      convert ((hf.diff x hx).mul (hg.diff x hx)).mul (hasDerivAt_id' x) using 1
      simp only [Pi.mul_apply]
      ring
  have hb := gaussian_integrate_parts (f := F) (g := G) hi.int (hj.sub hk).int hd
  unfold G at hb
  rw [integral_sub hj.int hk.int,integral_add (hf.moments.mul hg.moments).int
    (hf.slopes.mul hg.slopes).int] at hb
  exact (sub_eq_zero.mp hb).symm

theorem GaussianProfile.adjoint (hf : GaussianProfile f df) (hg : GaussianProfile g dg)
    (hd₀ : HasDerivAt (fun x => f x*g x) (df 0*g 0+f 0*dg 0) 0) :
    (∫ x, f x*gaussD g dg x ∂standardG) = -(∫ x, df x*g x ∂standardG) := by
  let F := fun x => f x*g x
  let G := fun x => f x*gaussD g dg x + df x*g x
  have hi := hf.moments.mul hg.moments
  have hj := hf.moments.mul hg.gaussD_moments
  have hk := hf.slopes.mul hg.moments
  have hd (x : ℝ) : HasDerivAt F (x*F x+G x) x := by
    have hx : HasDerivAt F (df x*g x+f x*dg x) x := by
      by_cases hx : x = 0
      · subst x;exact hd₀
      · exact (hf.diff _ hx).mul (hg.diff _ hx)
    convert hx using 1
    unfold F G gaussD
    ring
  have hb := gaussian_integrate_parts (f := F) (g := G) hi.int (hj.add hk).int hd
  unfold G at hb
  rw [integral_add hj.int hk.int] at hb
  exact eq_neg_of_add_eq_zero_left hb

theorem GaussianProfile.adjoint_zero (hf : GaussianProfile f df) (hg : GaussianProfile g dg)
    (hd : HasDerivAt g (dg 0) 0) (hz : g 0 = 0) :
    (∫ x, f x*gaussD g dg x ∂standardG) = -(∫ x, df x*g x ∂standardG) := by
  apply hf.adjoint hg
  rw [hz,mul_zero,zero_add]
  exact product_zero_deriv hf.cont.continuousAt hd hz

end
end V8.RealModel
