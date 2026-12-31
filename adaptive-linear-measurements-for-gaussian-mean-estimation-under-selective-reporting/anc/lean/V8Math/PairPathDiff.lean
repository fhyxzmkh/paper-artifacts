import V8Math.PairPath

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem pairPath_deriv (a ε t x : ℝ) (hx : slideArg a ε t x ≠ 0) :
    HasDerivAt (fun s => pairPath a ε s x) (ε^3 * slideTerm a ε t x) t := by
  have h1 := ((slideA_deriv a ε t x).const_mul ε).const_add 1
  have h2 := (slideB_deriv a ε t x hx).const_mul (ε^2)
  have h := (slideWeight_deriv a ε t x).mul (h1.add h2)
  convert h using 1
  · rfl
  · simp only [Pi.add_apply,slideTerm,pairG,pairA,pairB,pairD3,pairD2P,pairDQ,pairDP,gaussD,quadHermite]
    ring

theorem pairDP_cont : Continuous pairDP :=
  continuous_iff_continuousAt.mpr fun x => (pairDP_deriv x).continuousAt

theorem pairD2P_cont : Continuous pairD2P := by
  rw [show pairD2P = fun x => (x^2-1)*pairP x-3*x*pairSlope x from funext pairD2P_eq]
  have hp := pairP_cont
  have hs := pairSlope_cont
  fun_prop

theorem pairD3_cont : Continuous pairD3 := by unfold pairD3 gaussD quadHermite; fun_prop

theorem pairPath_cont (a ε x : ℝ) : Continuous (fun t => pairPath a ε t x) := by
  have hp := pairP_cont
  have hq := pairQ_cont
  have hd := pairDP_cont
  unfold pairPath pairA pairB slideWeight slideArg quadHermite
  fun_prop

theorem slideTerm_meas (a ε : ℝ) :
    Measurable (Function.uncurry (slideTerm a ε)) := by
  have hs := signStep_meas
  have hq := pairQ_cont.measurable
  have hp := pairSlope_cont.measurable
  have hd := pairD2P_cont.measurable
  have hc := pairD3_cont.measurable
  unfold Function.uncurry slideTerm pairG pairDQ pairQ' gaussD slideWeight slideArg
  fun_prop

theorem slideTerm_integrable (a ε x : ℝ) :
    IntegrableOn (fun t => slideTerm a ε t x) (Icc 0 1) volume := by
  let A := fun t => slideWeight a ε t x * (a*pairSlope (slideArg a ε t x))
  let B := fun t => slideWeight a ε t x *
    (-a * (slideArg a ε t x * pairQ (slideArg a ε t x)) +
     a^2*(1-t)*pairD2P (slideArg a ε t x) + a^3*(1-t)^2/2*pairD3 (slideArg a ε t x))
  have ha : Continuous A := by
    have h := pairSlope_cont
    unfold A slideWeight slideArg
    fun_prop
  have hb : Continuous B := by
    have hp := pairQ_cont
    have hd := pairD2P_cont
    have hc := pairD3_cont
    unfold B slideWeight slideArg
    fun_prop
  have hs : UniformBound signStep := sign_shape.uniform
  have hi : IntegrableOn (fun t => A t*signStep (slideArg a ε t x)) (Icc 0 1) volume :=
    (hs.comp (fun t => slideArg a ε t x)).mul_integrable
      (signStep_meas.comp (by unfold slideArg; fun_prop)) ha.integrableOn_Icc
  have he : (fun t => slideTerm a ε t x) =
      (fun t => A t * signStep (slideArg a ε t x) + B t) := by
    funext t
    unfold slideTerm pairG pairDQ gaussD pairQ' A B
    ring
  rw [he]
  exact hi.add hb.integrableOn_Icc

end
end V8.RealModel
