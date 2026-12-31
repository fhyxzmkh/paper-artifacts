import V8Math.PilotTable
import V8Math.PairIntervals

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

structure PilotPoly where
  c0 : ℝ
  c1 : ℝ
  c2 : ℝ
  c3 : ℝ
  c4 : ℝ
  c5 : ℝ
  c6 : ℝ

namespace PilotPoly

def eval (p : PilotPoly) (x : ℝ) :=
  p.c0 + p.c1*x + p.c2*x^2 + p.c3*x^3 + p.c4*x^4 + p.c5*x^5 + p.c6*x^6

def budget (p : PilotPoly) :=
  p.c0 + p.c1*(1/10^16) + p.c2*0.017 + p.c3*0.011 + p.c4*0.0067 + p.c5*0.0024 + p.c6*0.0008

structure Covers (p b : PilotPoly) : Prop where
  h0 : RealBracket p.c0 0 b.c0
  h1 : RealBracket p.c1 0 b.c1
  h2 : |p.c2| ≤ b.c2
  h3 : |p.c3| ≤ b.c3
  h4 : |p.c4| ≤ b.c4
  h5 : |p.c5| ≤ b.c5
  h6 : |p.c6| ≤ b.c6

variable {p b : PilotPoly}

theorem Covers.sup (hp : Covers p b) {x : ℝ} (hx : |x| ≤ 1.65) : |p.eval x| ≤ b.eval 1.65 := by
  have h0 := hp.h0.abs_bound (neg_nonpos.mpr (hp.h0.lower.trans hp.h0.upper)) le_rfl
  have h1 := hp.h1.abs_bound (neg_nonpos.mpr (hp.h1.lower.trans hp.h1.upper)) le_rfl
  have hk {a d : ℝ} (ha : |a| ≤ d) (k : ℕ) : |a*x^k| ≤ d*1.65^k := by
    rw [abs_mul,abs_pow]
    exact mul_le_mul ha (pow_le_pow_left₀ (abs_nonneg _) hx _) (by positivity)
      ((abs_nonneg _).trans ha)
  have ht (u v U V : ℝ) (hu : |u| ≤ U) (hv : |v| ≤ V) :
      |u+v| ≤ U+V := (abs_add_le _ _).trans (add_le_add hu hv)
  unfold eval
  exact ht _ _ _ _ (ht _ _ _ _ (ht _ _ _ _ (ht _ _ _ _ (ht _ _ _ _ (ht _ _ _ _ h0
    (by simpa only [pow_one] using hk h1 1)) (hk hp.h2 2)) (hk hp.h3 3)) (hk hp.h4 4))
      (hk hp.h5 5)) (hk hp.h6 6)

theorem Covers.upper (hp : Covers p b) (x : ℝ) :
    p.eval x ≤ b.c0 + p.c1*x + b.c2*|x|^2 + b.c3*|x|^3 + b.c4*|x|^4 +
      b.c5*|x|^5 + b.c6*|x|^6 := by
  have hk {a d : ℝ} (ha : |a| ≤ d) (k : ℕ) : a*x^k ≤ d*|x|^k := by
    apply (le_abs_self _).trans
    rw [abs_mul,abs_pow]
    exact mul_le_mul_of_nonneg_right ha (by positivity)
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add
    (add_le_add hp.h0.upper le_rfl) (hk hp.h2 2)) (hk hp.h3 3)) (hk hp.h4 4)) (hk hp.h5 5))
    (hk hp.h6 6)

end PilotPoly

theorem integral_seven {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {a b c d e f g : Ω → ℝ} (ha : Integrable a P) (hb : Integrable b P)
    (hc : Integrable c P) (hd : Integrable d P) (he : Integrable e P)
    (hf : Integrable f P) (hg : Integrable g P) :
    (∫ x, a x+b x+c x+d x+e x+f x+g x ∂P) =
      (∫ x, a x ∂P)+(∫ x, b x ∂P)+(∫ x, c x ∂P)+(∫ x, d x ∂P)+(∫ x, e x ∂P)+
      (∫ x, f x ∂P)+(∫ x, g x ∂P) := by
  have h5 : Integrable (fun x => a x+b x+c x+d x+e x) P := (((ha.add hb).add hc).add hd).add he
  have h6 : Integrable (fun x => a x+b x+c x+d x+e x+f x) P := h5.add hf
  rw [integral_add h6 hg,integral_add h5 hf,integral_five ha hb hc hd he]

end
end V8.RealModel
