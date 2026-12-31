import V8Math.PairSlopeMix

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem pairDQ_D2P :
    (∫ x, pairDQ x*pairD2P x ∂standardG) = -2*(pairM₀+pairM₂) := by
  unfold pairDQ pairD2P
  rw [profileQ.gram profileDP,pairQ_DP,pairQ'_DP']
  ring

theorem pairDQ_D3 :
    (∫ x, pairDQ x*pairD3 x ∂standardG) = 3*pairM₁ := by
  unfold pairDQ pairD3
  rw [profileQ.gram profileQuad,pairQ_quad]
  simp_rw [mul_left_comm (pairQ' _) (2:ℝ),integral_const_mul,pairQ'_first]
  ring

theorem pairD2P_second : (∫ x, pairD2P x^2 ∂standardG) = 8/3+13*pairStar/3 := by
  have hh := profileDP.gram profileDP
  simp only [← sq,pairDP_second,pairDP'_second] at hh
  unfold pairD2P
  rw [hh]
  ring

theorem pairD2P_D3 :
    (∫ x, pairD2P x*pairD3 x ∂standardG) = -6*pairC := by
  unfold pairD2P pairD3
  rw [profileDP.gram profileQuad,pairDP_quad,pairDP'_linear]
  ring

theorem pairD3_second : (∫ x, pairD3 x^2 ∂standardG) = 6 := by
  have hh := profileQuad.gram profileQuad
  simp only [← sq,quadHermite_second,mul_pow,integral_const_mul,standardG_second] at hh
  unfold pairD3
  rw [hh]
  norm_num

def pairA (a x : ℝ) := pairP x-a*x
def pairB (a x : ℝ) := pairQ x+a*pairDP x+a^2/2*quadHermite x
def pairG (a v x : ℝ) := a*pairDQ x + a^2*v*pairD2P x + a^3*v^2/2*pairD3 x

def pairX (a : ℝ) := pairScoreVariance+(a-pairC)^2
def pairY (a : ℝ) :=
  1/3-2*pairM₀*a+(4/3+pairStar+pairM₁)*a^2-2*pairC*a^3+a^4/2
def pairJGram (a : ℝ) :=
  a^2*(1/3+pairStar-2*(pairM₀+pairM₂)*a+
    (8/3+13*pairStar/3+3*pairM₁)/3*a^2-3*pairC/2*a^3+3/10*a^4)

theorem moments_pairA (a : ℝ) : GaussianMoments (pairA a) :=
  moments_pairP.sub (GaussianMoments.id.scale a)

theorem moments_pairB (a : ℝ) : GaussianMoments (pairB a) :=
  (moments_pairQ.add (profileDP.moments.scale a)).add (moments_quad.scale _)

theorem moments_pairG (a v : ℝ) : GaussianMoments (pairG a v) :=
  ((profileQ.gaussD_moments.scale a).add (profileDP.gaussD_moments.scale _)).add
    (profileQuad.gaussD_moments.scale _)

theorem pairA_formula (a x : ℝ) :
    pairA a x = -capScore 2 x+(pairC-a)*x := by
  rw [capScore_two,pairA,pairP,pairC]
  ring

theorem pairA_odd (a x : ℝ) : pairA a (-x) = -pairA a x := by
  rw [pairA_formula,pairA_formula,capScore_odd]
  ring

theorem pairP_odd (x : ℝ) : pairP (-x) = -pairP x := by
  rw [pairP,pairP,oddGaussianTail_odd,mul_neg]

theorem pairSlope_even (x : ℝ) : pairSlope (-x) = pairSlope x := by
  rw [pairSlope,pairSlope,tailSlope_eq,tailSlope_eq,neg_sq]

theorem pairB_even (a x : ℝ) : pairB a (-x) = pairB a x := by
  unfold pairB pairDP gaussD quadHermite
  rw [pairQ_even,pairSlope_even,pairP_odd,neg_sq]
  ring

theorem pairG_odd (a v x : ℝ) : pairG a v (-x) = -pairG a v x := by
  unfold pairG pairDQ gaussD pairQ'
  rw [pairD2P_eq,pairD2P_eq,pairD3_eq,pairD3_eq,signStep_odd,pairQ_even,
    pairP_odd,pairSlope_even]
  ring

theorem pairA_mean (a : ℝ) : (∫ x, pairA a x ∂standardG) = 0 :=
  integral_odd_standardG (moments_pairA _).meas (pairA_odd _)

theorem pairB_mean (a : ℝ) : (∫ x, pairB a x ∂standardG) = 0 := by
  unfold pairB
  have hi := moments_pairQ.add (profileDP.moments.scale a)
  rw [integral_add hi.int (moments_quad.int.const_mul _),integral_add moments_pairQ.int
    (profileDP.moments.int.const_mul _),integral_const_mul,integral_const_mul,
    pairQ_mean,pairDP_mean,quadHermite_mean]
  ring

theorem pairG_mean (a v : ℝ) : (∫ x, pairG a v x ∂standardG) = 0 :=
  integral_odd_standardG (moments_pairG _ _).meas (pairG_odd _ _)

end
end V8.RealModel
