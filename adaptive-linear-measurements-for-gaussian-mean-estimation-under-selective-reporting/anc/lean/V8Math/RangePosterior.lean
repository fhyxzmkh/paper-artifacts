import V8Math.RangeFamily

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {K : Type} [Fintype K] {R : K → ℝ} {H : K → ℝ → ℝ} {l : ℕ}

variable {M t : ℝ} {S : Finset K}

def remainingPart (H : K → ℝ → ℝ) (S : Finset K) (M t : ℝ) (z : ℝ) :=
  centerAtG (rangePart H S) (postSample M t z)

def LiveAt (R : K → ℝ) (l : ℕ) (S : Finset K) (M t : ℝ) :=
  ∀ k ∈ S, Survives (R k) (roundLevel l (R k) l) M t

namespace RangeFamily

omit [Fintype K] in
theorem posterior_term (h : RangeFamily R H) (hl : 0 < l) (k : K)
    (hk : Survives (R k) (roundLevel l (R k) l) M t) :
    MemLp (fun z => H k (postSample M t z)) 2 standardG ∧
    (∫ z, H k (postSample M t z)^2 ∂standardG) ≤
      4*(roundWeight l (R k)*priorEnergy (H k)) := by
  let g := fun u => H k u ^ 2
  have mg : Measurable g := (h.meas k).pow_const _
  have hm : t < 1 := by linarith [hk.upper]
  have he := roundLevel_terminal (h.large k) hl
  have hw (u : ℝ) : g u * postRatio M t u ≤ 4*roundWeight l (R k)*g u := by
    by_cases hu : |u| ≤ 2*R k
    · rw [mul_comm (g u)]
      exact mul_le_mul_of_nonneg_right (by linarith [hk.ratio hu,he.1,he.2]) (sq_nonneg _)
    · simp [g,h.support k u (lt_of_not_ge hu)]
  have hi := (h.lp k).integrable_sq.const_mul (4*roundWeight l (R k))
  have hj : Integrable (fun u => g u * postRatio M t u) standardG :=
    hi.mono' (mg.mul (postRatio_meas M t)).aestronglyMeasurable (ae_of_all _ fun u =>
      (Real.norm_of_nonneg (mul_nonneg (show 0 ≤ g u from sq_nonneg _) (postRatio_nonneg M t u))).trans_le (hw u))
  refine ⟨(memLp_two_iff_integrable_sq ((h.meas k).comp (postSample_meas M t)).aestronglyMeasurable
    ).mpr ((postSample_integrable M hm mg).mpr hj),?_⟩
  change (∫ z, g (postSample M t z) ∂standardG) ≤ _
  rw [(postRatio_law M hm).expect (postSample_meas _ _) mg]
  refine (integral_mono hj hi hw).trans_eq ?_
  rw [integral_const_mul,priorEnergy,mul_assoc]

theorem posterior_part (h : RangeFamily R H) (hl : 0 < l) (hs : LiveAt R l S M t) :
    MemLp (fun z => rangePart H S (postSample M t z)) 2 standardG ∧
    (∫ z, rangePart H S (postSample M t z)^2 ∂standardG) ≤ 4*rangeBudget l R H := by
  have hi := fun k hk => (h.posterior_term hl k (hs k hk)).1
  refine ⟨memLp_finsetSum _ hi,?_⟩
  simp_rw [h.part_square]
  rw [integral_finsetSum _ (fun k hk => (hi k hk).integrable_sq)]
  refine (Finset.sum_le_sum (fun k hk => (h.posterior_term hl k (hs k hk)).2)).trans ?_
  rw [← Finset.mul_sum]
  exact mul_le_mul_of_nonneg_left (h.total_budget _ _) (by norm_num)

theorem remaining_lp (h : RangeFamily R H) (hl : 0 < l) (hs : LiveAt R l S M t) :
    MemLp (remainingPart H S M t) 2 standardG :=
  (h.posterior_part hl hs).1.sub (memLp_const _)

theorem remaining_mean (h : RangeFamily R H) (hl : 0 < l) (hs : LiveAt R l S M t) :
    (∫ z, remainingPart H S M t z ∂standardG)^2 ≤ rangeBudget l R H * (6*(M^2+t^2)) := by
  have hi := (h.posterior_part hl hs).1.integrable (by norm_num)
  unfold remainingPart centerAtG
  rw [integral_sub hi (integrable_const _),integral_const,probReal_univ,one_smul]
  rcases S.eq_empty_or_nonempty with hh|⟨k,hk⟩
  · simp only [hh,rangePart,Finset.sum_empty,integral_zero,sub_zero,ne_eq,OfNat.ofNat_ne_zero,
      not_false_eq_true,zero_pow]
    exact mul_nonneg (h.budget_nonneg _) (by positivity)
  · have ha := hs k hk
    refine (postMean_shift ha.small ha.lower ha.upper (h.part_meas S) (h.part_lp S)).trans ?_
    exact mul_le_mul_of_nonneg_right (h.prior_budget l S) (by positivity)

theorem remaining_variance (h : RangeFamily R H) (hl : 0 < l) (hs : LiveAt R l S M t) :
    (1-t)⁻¹*(∫ z, centerAtG (remainingPart H S M t) z^2 ∂standardG) ≤ 8*rangeBudget l R H := by
  obtain ⟨hi,he⟩ := h.posterior_part hl hs
  have hv : centerAtG (remainingPart H S M t) =
      centerAtG (fun z => rangePart H S (postSample M t z)) := by
    funext x
    unfold centerAtG remainingPart
    unfold centerAtG
    rw [integral_sub (hi.integrable (by norm_num)) (integrable_const _),
      integral_const,probReal_univ,one_smul]
    ring
  rw [hv]
  rcases S.eq_empty_or_nonempty with hh|⟨k,hk⟩
  · simp only [hh,rangePart,Finset.sum_empty,centerAtG,integral_zero,sub_zero,ne_eq,
      OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,mul_zero]
    exact mul_nonneg (by norm_num) (h.budget_nonneg _)
  · have hu := (hs k hk).upper
    have ht : 0 < 1-t := by linarith
    have ha : (1-t)⁻¹ ≤ 2 := by rw [inv_le_iff_one_le_mul₀ ht];linarith
    refine (mul_le_mul ha ((centerAtG_second hi).trans he)
      (integral_nonneg (fun _ => sq_nonneg _)) (by norm_num)).trans_eq ?_
    ring

end RangeFamily

end
end V8.RealModel
