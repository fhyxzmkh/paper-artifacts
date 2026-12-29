import SpectralClass
open MeasureTheory Filter Topology Finset Real
namespace Polar
noncomputable section

def excess (x : Draw) := obs x - empirical clip x

lemma excess_nn (x : Draw) : 0 ≤ excess x :=
  sub_nonneg.mpr (emp_mono x (f:=clip) (g:=fun r => r) (fun _ _ => min_le_left _ _))

theorem gaussian_excess {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n in atTop, ∃ b : Input n → ℝ,
      Integrable b (ensemble n) ∧ (∀ x, excess ⟨n,x⟩ ≤ b x) ∧
        (∫ x, b x ∂ensemble n) ≤ ε := by
  have ha := alpha_pos
  have hl := clipped_mean.eventually (lt_mem_nhds (show alpha-ε/3 < alpha by linarith))
  have hw : ∀ᶠ n in atTop, Exceptional
      {x : Input n | alpha-ε/3 < empirical clip ⟨n,x⟩} (ε/3/alpha) :=
    hl _ (by positivity)
  have hu : ∀ᶠ n in atTop, (∫ x, nucMean x ∂ensemble n) < alpha+ε/3 :=
    gaussian_nuclear_mean.eventually (gt_mem_nhds (show alpha < alpha+ε/3 by linarith))
  filter_upwards [hw,hu] with n h u
  obtain ⟨b,ib,hb,hc,hi⟩ := h
  have hs : Integrable (fun x => nucMean x - (alpha-ε/3)) (ensemble n) :=
    (nuc_integrable n).sub (integrable_const _)
  refine ⟨fun x => nucMean x-(alpha-ε/3)+alpha*b x,hs.add (ib.const_mul _),?_,?_⟩
  · intro x
    change nucMean x - empirical clip ⟨n,x⟩ ≤ _
    by_cases h : alpha-ε/3 < empirical clip ⟨n,x⟩
    · linarith [mul_nonneg ha.le (hb x)]
    have h0 : 0 ≤ empirical clip ⟨n,x⟩ := by
      rw [← emp_const 0 (⟨n,x⟩ : Draw)]
      exact emp_mono _ (fun _ hn => le_min hn (by norm_num))
    linarith [mul_le_mul_of_nonneg_left (hc x h) ha.le]
  · rw [integral_add hs (ib.const_mul _),integral_sub (nuc_integrable n) (integrable_const _),
      integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    rw [le_div_iff₀ ha] at hi
    linarith

lemma excess_sum (x : Draw) :
    excess x = (∑ i, max (sv (Matrix.of x.2) i-2) 0) / dim x.1 := by
  unfold excess obs nucMean empirical
  rw [← sub_div,← sum_sub_distrib]
  congr 1
  apply sum_congr rfl
  intro i _
  unfold clip
  rcases le_total (sv (Matrix.of x.2) i) 2 with h|h
  · rw [min_eq_left h,max_eq_right (sub_nonpos.mpr h),sub_self]
  · rw [min_eq_right h,max_eq_left (sub_nonneg.mpr h)]

lemma floor_deficit {t x : ℝ} (ht : 0 < t) (hx : 0 ≤ x) :
    max (1/(t^2+4)-1/(t^2+x^2)) 0 ≤ (1/(t^2+4)) * max (x-2) 0 := by
  apply max_le _ (by positivity)
  by_cases h : x ≤ 2
  · rw [max_eq_right (sub_nonpos.mpr h),mul_zero]
    apply sub_nonpos.mpr
    exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
  · rw [max_eq_left (by linarith : 0 ≤ x-2)]
    field_simp
    have hs : 0 ≤ x-2 := by linarith
    have hg : x+2 ≤ t^2+x^2 := by nlinarith [sq_nonneg t]
    linarith only [mul_le_mul_of_nonneg_left hg hs]

end
end Polar

#print axioms Polar.excess_nn
#print axioms Polar.gaussian_excess
#print axioms Polar.excess_sum
#print axioms Polar.floor_deficit
