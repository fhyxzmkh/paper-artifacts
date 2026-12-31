import V8Math.MillPolynomial

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millAverage (q δ a b c : ℝ) :=
  a+q*(-0.7394-1.457*(b-1)+0.025*(a+1-2*b)+0.74^2*q)+
  2*(0.8*δ)*(c+0.74*q)+(0.8*δ)^2+q*(800*0.012*capBiasUnit*δ+1/10^16)

theorem mill_major_integral {X : Type} [MeasurableSpace X] {P : Measure X} [IsProbabilityMeasure P]
    {f : X → ℝ} (hi : MemLp f 2 P) (q δ : ℝ) :
    Integrable (fun x => millMajor q δ (f x)) P ∧
    (∫ x, millMajor q δ (f x) ∂P) =
      millAverage q δ (∫ x, f x^2 ∂P) (∫ x, f x ∂P) (∫ x, |f x| ∂P) := by
  let a := 1+0.025*q
  let b := -(1.457+2*0.025)*q
  let c := 2*(0.8*δ)
  let v := q*(-0.7394+1.457+0.025+0.74^2*q)+2*(0.8*δ)*(0.74*q)+
    (0.8*δ)^2+q*(800*0.012*capBiasUnit*δ+1/10^16)
  have he (x) : millMajor q δ (f x) = a*f x^2+b*f x+c*|f x|+v := by
    unfold millMajor a b c v millPoly;ring
  have hf := hi.integrable (by norm_num)
  have h₁ : Integrable (fun x => a*f x^2+b*f x) P := (hi.integrable_sq.const_mul _).add (hf.const_mul _)
  have h₂ : Integrable (fun x => a*f x^2+b*f x+c*|f x|) P := h₁.add (hf.abs.const_mul _)
  simp_rw [he]
  refine ⟨h₂.add (integrable_const _),?_⟩
  rw [integral_add h₂ (integrable_const _),integral_add h₁ (hf.abs.const_mul _),
    integral_add (hi.integrable_sq.const_mul _) (hf.const_mul _),integral_const_mul,integral_const_mul,
    integral_const_mul,integral_const,probReal_univ,one_smul]
  unfold millAverage a b c v
  ring

def millEnd (s q : ℝ) :=
  1+s+q*(-0.7394+0.025*0.0112+0.74^2*q)+(0.02*s)^2/0.12+1/10^17

theorem mill_average_le {q r a c s : ℝ}
    (hq : q ∈ Icc (0:ℝ) 0.0144) (hr : r ∈ Icc (0:ℝ) 1)
    (ha : a ≤ r^2+s*(1+0.02*√(1-r))) (hs : s*(1+0.02*√(1-r)) ≤ 0.0112)
    (hc : c ≤ 0.106+0.9*r) :
    millAverage q (1-r) a r c+1/10^20 ≤ millEnd s q := by
  have hd := sub_nonneg.mpr hr.2
  have he := (millBudget_small hq).2
  have ht : c+0.74*q ≤ 0.121+0.9*r := by linarith only [hc,he]
  have hp := mul_le_mul_of_nonneg_left (millP_neg hq hr).le hd
  have hm : 0.02*s*√(1-r)-0.03*(1-r) ≤ (0.02*s)^2/0.12 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ) < 0.12)]
    linarith only [sq_nonneg (0.02*s-0.06*√(1-r)),Real.sq_sqrt hd]
  have hb : a+1-2*r ≤ (1-r)^2+0.0112 := by linarith only [ha,hs]
  have hh := mul_le_mul_of_nonneg_left hb hq.1
  have hi := mul_le_mul_of_nonneg_left ht hd
  have hu : q*(1/(10:ℝ)^16)+1/10^20 ≤ 1/10^17 := by linarith only [hq.2]
  unfold millP at hp
  unfold millAverage millEnd
  linarith only [ha,hh,hi,hp,hm,hu]

end
end V8.RealModel
