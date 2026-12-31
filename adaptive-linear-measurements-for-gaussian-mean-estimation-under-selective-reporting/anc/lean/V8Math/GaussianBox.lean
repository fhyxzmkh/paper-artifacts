import V8Math.GaussianCut

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def gaussianOK (x p q : ℚ) : Bool :=
  let a := expRat (-x^2/2) 61
  let b := tailRat x 61
  let l := (0.39894228040143:ℚ)
  let h := (0.39894228040144:ℚ)
  let δ := (1/10^10:ℚ)
  let e := (1/10^21:ℚ)
  decide (0 ≤ x ∧ x ≤ 4.25 ∧ 0 ≤ a ∧ 0 ≤ b ∧ p-δ+e ≤ l*a ∧ h*a ≤ p+δ-e ∧
    q-δ+e ≤ 1/2-h*b ∧ 1/2-l*b ≤ q+δ-e)

def GaussianBox (x p q : ℝ) :=
  p-1/10^10 < phi x ∧ phi x < p+1/10^10 ∧ q-1/10^10 < Q x ∧ Q x < q+1/10^10

theorem box_enclose {x p q a b u e : ℝ}
    (h : 0 ≤ a ∧ 0 ≤ b ∧ p-1/10^10+1/10^21 ≤ 0.39894228040143*a ∧
      0.39894228040144*a ≤ p+1/10^10-1/10^21 ∧
      q-1/10^10+1/10^21 ≤ 1/2-0.39894228040144*b ∧
      1/2-0.39894228040143*b ≤ q+1/10^10-1/10^21)
    (hp : |phi x-u*a| ≤ e/5) (hq : |Q x-(1/2-u*b)| ≤ e)
    (hu : 0.39894228040143 < u ∧ u < 0.39894228040144)
    (he : e < 1/10^21) : GaussianBox x p q := by
  obtain ⟨ha,hb,h₁,h₂,h₃,h₄⟩ := h
  obtain ⟨hp₁,hp₂⟩ := abs_le.mp hp
  obtain ⟨hq₁,hq₂⟩ := abs_le.mp hq
  have hl := mul_le_mul_of_nonneg_right hu.1.le ha
  have hh := mul_le_mul_of_nonneg_right hu.2.le ha
  have kl := mul_le_mul_of_nonneg_right hu.1.le hb
  have kh := mul_le_mul_of_nonneg_right hu.2.le hb
  unfold GaussianBox
  constructor
  · linarith only [hp₁,he,hl,h₁]
  refine ⟨?_,?_,?_⟩
  · linarith only [hp₂,he,hh,h₂]
  · linarith only [hq₁,he,kh,h₃]
  · linarith only [hq₂,he,kl,h₄]

set_option maxRecDepth 5000 in
theorem gaussianOK_sound (x p q : ℚ) (h : gaussianOK x p q = true) :
    GaussianBox x p q := by
  unfold gaussianOK at h
  dsimp only at h
  obtain ⟨hx,hx',ha,hb,h₁,h₂,h₃,h₄⟩ := of_decide_eq_true h
  have hx₀ := (Rat.cast_le (K := ℝ)).mpr hx
  have hx₁ := (Rat.cast_le (K := ℝ)).mpr hx'
  have ha' := (Rat.cast_le (K := ℝ)).mpr ha
  have hb' := (Rat.cast_le (K := ℝ)).mpr hb
  have hp := (Rat.cast_le (K := ℝ)).mpr h₁
  have hp' := (Rat.cast_le (K := ℝ)).mpr h₂
  have hq := (Rat.cast_le (K := ℝ)).mpr h₃
  have hq' := (Rat.cast_le (K := ℝ)).mpr h₄
  push_cast [expRat_cast,tailRat_cast] at hx₀ hx₁ ha' hb' hp hp' hq hq'
  have hx'' : (x:ℝ) ∈ Icc (0:ℝ) 4.25 := ⟨hx₀,hx₁⟩
  exact box_enclose (e := polyError) (u := stdPeak) (a := expCut 61 (-(x:ℝ)^2/2))
    (b := tailCut 61 x) ⟨ha',hb',hp,hp',hq,hq'⟩ (phiCut_error hx'') (QCut_error hx'')
    peak_interval polyError_small

end
end V8.RealModel
