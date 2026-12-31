import V8Math.LaplaceConvex

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {k l q a b : ℝ} {f : ℝ → ℂ}

def greenRatio (f : ℝ → ℂ) (q : ℝ) := (∫ z, greenMass (capEntire f) q z) / π

theorem greenMass_nonneg (F : ℂ → ℂ) (q : ℝ) (z : ℂ) : 0 ≤ greenMass F q z :=
  mul_nonneg (diskDensity_nonneg _ _ _) (laplaceTail_nonneg _ _)

theorem greenRatio_nonneg (f : ℝ → ℂ) (q : ℝ) : 0 ≤ greenRatio f q :=
  div_nonneg (integral_nonneg (greenMass_nonneg _ _)) Real.pi_pos.le

theorem normalized_capPhi (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    (capPhi f q-1)/q^2 = greenRatio f q := by
  have h : 0 < q := by linarith
  rw [(greenMass_integral hq hf hm).2,greenRatio]
  field_simp

theorem capPhi_ge_one (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    1 ≤ capPhi f q := by
  apply sub_nonneg.mp
  rw [(greenMass_integral hq hf hm).2]
  exact mul_nonneg (by positivity) (integral_nonneg (greenMass_nonneg _ _))

theorem greenRatio_interpolate (hk : 2 ≤ k) (hl : 2 ≤ l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    greenRatio f (a*k+b*l) ≤ greenRatio f k ^ a * greenRatio f l ^ b := by
  rcases ha.eq_or_lt with ha|ha
  · subst a
    simp only [zero_add] at hab
    simp [hab]
  rcases hb.eq_or_lt with hb|hb
  · subst b
    simp only [add_zero] at hab
    simp [hab]
  have hq : 2 ≤ a*k+b*l := by nlinarith
  have h0 (r : ℝ) : 0 ≤ᵐ[volume] greenMass (capEntire f) r :=
    ae_of_all _ (greenMass_nonneg _ _)
  have hi := weighted_integral ha hb hab (greenMass_integral hk hf hm).1
    (greenMass_integral hl hf hm).1 (greenMass_integral hq hf hm).1 (h0 k) (h0 l)
    (greenMass_interpolate _ hk hl ha hb hab)
  unfold greenRatio
  rw [Real.div_rpow (integral_nonneg (greenMass_nonneg _ _)) pi_pos.le,
    Real.div_rpow (integral_nonneg (greenMass_nonneg _ _)) pi_pos.le, div_mul_div_comm,
    ← Real.rpow_add pi_pos,hab,Real.rpow_one]
  exact div_le_div_of_nonneg_right hi pi_pos.le

theorem capPhi_log_convex (hk : 2 ≤ k) (hl : 2 ≤ l)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    (capPhi f (a*k+b*l)-1)/(a*k+b*l)^2 ≤
      ((capPhi f k-1)/k^2)^a * ((capPhi f l-1)/l^2)^b := by
  rw [normalized_capPhi (by nlinarith : 2 ≤ a*k+b*l) hf hm,
    normalized_capPhi hk hf hm,normalized_capPhi hl hf hm]
  exact greenRatio_interpolate hk hl ha hb hab hf hm

end
end V8.RealModel
