import V8Math.CycleFactors

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f g h : ℝ → ℝ}

theorem left_outer_zero (f g : ℝ → ℝ) (hh : CenteredFactor h) :
    (∫ p, f p.1*pairOuter g h p ∂planeG) = 0 := by
  simp only [pairOuter,← mul_assoc]
  rw [integral_prod_mul (fun x => f x*g x) h,hh.zero,mul_zero]

theorem outer_left_square (hf : CenteredFactor f) (hg : CenteredFactor g) :
    (∫ p, (f p.1+pairOuter g g p)^2 ∂planeG) =
      (∫ x, f x^2 ∂standardG) + (∫ x, g x^2 ∂standardG)^2 := by
  rw [mean_sq_sum hf.left.lp (hg.outer hg).lp,integral_fun_fst (fun x => f x^2),
    probReal_univ,one_smul,pairOuter_sq,left_outer_zero _ _ hg,sq (∫ x, g x^2 ∂standardG)]
  ring

theorem outer_mixed_square (hf : CenteredFactor f) (hg : CenteredFactor g) (hh : CenteredFactor h)
    (ho : (∫ x, g x*h x ∂standardG) = 0) :
    (∫ p, (f p.1+pairOuter g h p+pairOuter h g p)^2 ∂planeG) =
      (∫ x, f x^2 ∂standardG) + 2*(∫ x, g x^2 ∂standardG)*(∫ x, h x^2 ∂standardG) := by
  have he := gram_three hf.left.lp (hg.outer hh).lp (hh.outer hg).lp 1 1 1
  simp only [one_mul,integral_fun_fst (fun x => f x^2),probReal_univ,one_smul,pairOuter_sq,
    left_outer_zero _ _ hh,left_outer_zero _ _ hg,pairOuter_dot,ho] at he
  rw [he]
  ring

def edgeLinear (a : ℝ) (p : ℝ × ℝ) := pairA a p.1
def edgeQuad (a : ℝ) (p : ℝ × ℝ) := pairB a p.1+pairOuter (pairA a) (pairA a) p
def edgeThird (a ε : ℝ) (p : ℝ × ℝ) :=
  pairE a ε p.1 + pairOuter (pairA a) (pairB a) p + pairOuter (pairB a) (pairA a) p
def pairD (a ε x : ℝ) := pairB a x+ε*pairE a ε x
def pairF (a ε x : ℝ) := pairA a x+ε*pairD a ε x
def edgeLast (a ε : ℝ) (p : ℝ × ℝ) :=
  ε*(pairOuter (pairA a) (pairE a ε) p + pairOuter (pairE a ε) (pairA a) p +
    pairOuter (pairD a ε) (pairD a ε) p)

def groupLinear (a : ℝ) := cycleSum (edgeLinear a)
def groupQuad (a : ℝ) := cycleSum (edgeQuad a)
def groupLead (a ε : ℝ) := cycleSum (edgeThird a ε)
def groupPairs (a ε : ℝ) := cycleSum (edgeLast a ε)
def groupTriple (a ε : ℝ) := tripleOuter (pairF a ε) (pairF a ε) (pairF a ε)
def groupRest (a ε : ℝ) (p : Group3) :=
  groupLead a ε p + groupPairs a ε p + groupTriple a ε p

variable {a ε : ℝ}

theorem factor_D (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) : CenteredFactor (pairD a ε) :=
  (factor_B a).add ((factor_E ha he).scale ε)

theorem factor_F (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) : CenteredFactor (pairF a ε) :=
  (factor_A a).add ((factor_D ha he).scale ε)

theorem edge_linear (a : ℝ) : CenteredEdge (edgeLinear a) := (factor_A a).left

theorem edge_quadratic (a : ℝ) : CenteredEdge (edgeQuad a) :=
  (factor_B a).left.add ((factor_A a).outer (factor_A a))

theorem edge_third (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    CenteredEdge (edgeThird a ε) :=
  ((factor_E ha he).left.add ((factor_A a).outer (factor_B a))).add
    ((factor_B a).outer (factor_A a))

theorem edge_last (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    CenteredEdge (edgeLast a ε) :=
  ((((factor_A a).outer (factor_E ha he)).add ((factor_E ha he).outer (factor_A a))).add
    ((factor_D ha he).outer (factor_D ha he))).scale ε

end
end V8.RealModel
