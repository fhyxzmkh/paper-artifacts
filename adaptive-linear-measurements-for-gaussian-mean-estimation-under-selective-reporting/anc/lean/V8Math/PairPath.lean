import V8Math.PairQuadratics

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def slideArg (a ε t x : ℝ) := x+a*ε*t
def slideWeight (a ε t x : ℝ) := Real.exp (-(a*ε*t)*x-(a*ε*t)^2/2)
def slideTerm (a ε t x : ℝ) := slideWeight a ε t x * pairG a (1-t) (slideArg a ε t x)
def pairPath (a ε t x : ℝ) :=
  slideWeight a ε t x * (1 + ε*pairA (a*(1-t)) (slideArg a ε t x)
    + ε^2*pairB (a*(1-t)) (slideArg a ε t x))
def upperPairWeight (a ε x : ℝ) := tiltTranslate (-(a*ε)) (pairWeight (-ε)) x

theorem slideTerm_eq (a ε t x : ℝ) :
    slideTerm a ε t x = tiltTranslate (-(a*ε*t)) (pairG a (1-t)) x := by
  simp only [slideTerm,slideArg,slideWeight,tiltTranslate,shiftLikelihood,neg_sq,sub_neg_eq_add]

theorem pairPath_start (a ε x : ℝ) :
    pairPath a ε 0 x = 1 + ε * pairA a x + ε^2 * pairB a x := by
  simp [pairPath,slideWeight,slideArg]

theorem pairPath_end (a ε x : ℝ) : pairPath a ε 1 x = upperPairWeight a ε x := by
  simp only [pairPath,slideWeight,slideArg,pairA,pairB,pairP,upperPairWeight,
    tiltTranslate,shiftLikelihood,pairWeight,neg_sq,sub_neg_eq_add,mul_one]
  ring

theorem slideArg_deriv (a ε t x : ℝ) :
    HasDerivAt (fun t => slideArg a ε t x) (a*ε) t := by
  simpa only [slideArg,mul_one] using (((hasDerivAt_id' t).const_mul (a*ε)).const_add x)

theorem slideWeight_deriv (a ε t x : ℝ) :
    HasDerivAt (fun t => slideWeight a ε t x)
      (-(a*ε)*slideArg a ε t x*slideWeight a ε t x) t := by
  have h := (hasDerivAt_id' t).const_mul (a*ε)
  have hh := ((h.neg.mul_const x).sub ((h.pow 2).div_const 2)).exp
  convert hh using 1
  · rfl
  · simp only [slideWeight,slideArg,Pi.neg_apply,Pi.pow_apply]
    norm_num
    ring

theorem slideA_deriv (a ε t x : ℝ) :
    HasDerivAt (fun t => pairA (a*(1-t)) (slideArg a ε t x))
      (pairSlope (slideArg a ε t x)*(a*ε) -
        ((-a)*slideArg a ε t x+a*(1-t)*(a*ε))) t := by
  have h := slideArg_deriv a ε t x
  have hv : HasDerivAt (fun s => a*(1-s)) (-a) t := by
    simpa using (((hasDerivAt_id' t).const_sub 1).const_mul a)
  exact ((pairP_deriv _).comp t h).sub (hv.mul h)

theorem slideB_deriv (a ε t x : ℝ) (hx : slideArg a ε t x ≠ 0) :
    HasDerivAt (fun t => pairB (a*(1-t)) (slideArg a ε t x))
      (pairQ' (slideArg a ε t x)*(a*ε) +
        ((-a)*pairDP (slideArg a ε t x)+a*(1-t)*(pairDP' (slideArg a ε t x)*(a*ε))) +
        ((-a)*(a*(1-t))*quadHermite (slideArg a ε t x) +
          (a*(1-t))^2/2*(2*slideArg a ε t x*(a*ε)))) t := by
  have h := slideArg_deriv a ε t x
  have hv : HasDerivAt (fun s => a*(1-s)) (-a) t := by
    simpa using (((hasDerivAt_id' t).const_sub 1).const_mul a)
  have hv2 : HasDerivAt (fun s => (a*(1-s))^2/2) ((-a)*(a*(1-t))) t := by
    convert (hv.pow 2).div_const 2 using 1
    norm_num
    ring
  exact (((pairQ_deriv hx).comp t h).add (hv.mul ((pairDP_deriv _).comp t h))).add
    (hv2.mul ((profileQuad.diff _ hx).comp t h))

end
end V8.RealModel
