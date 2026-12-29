import NuclearTails
open MeasureTheory Real Filter Topology Set
namespace Polar
noncomputable section

def floorK (t : ℝ) := t^2/(t^2+4)^2
def rowK (t : ℝ) := t * mpRoot t / (4+t^2)
def lowerK (d t : ℝ) := max (floorK t) (rowK t / (1+√d/(4*t^2)))

lemma atan_half : Tendsto (fun t : ℝ => arctan (t/2)) atTop (𝓝 (π/2)) :=
  (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).comp
    (tendsto_id.atTop_div_const (by norm_num : (0:ℝ)<2))

theorem floor_area : Integrable floorK posLine ∧ (∫ t, floorK t ∂posLine) = π/8 := by
  let F := fun t : ℝ => arctan (t/2)/4 - (t/(t^2+4))/2
  have hd (t : ℝ) : HasDerivAt F (floorK t) t := by
    have d := (hasDerivAt_arctan (t/2)).comp t ((hasDerivAt_id' t).div_const 2)
    have e := (hasDerivAt_id' t).div (((hasDerivAt_id' t).pow 2).add_const 4) (by dsimp; positivity)
    convert (d.div_const 4).sub (e.div_const 2) using 1
    · rfl
    unfold floorK
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hz : Tendsto (fun t : ℝ => t/(t^2+4)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero (𝕜:=ℝ))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht; positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with t ht
      field_simp
      linarith
  have hl : Tendsto F atTop (𝓝 (π/2/4-0/2)) :=
    (atan_half.div_const 4).sub (hz.div_const 2)
  have hn (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) : 0 ≤ floorK s := by unfold floorK; positivity
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) hn hl,?_⟩
  unfold posLine
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hn hl]
  simp [F]
  ring

lemma row_positive (t : ℝ) (ht : 0 < t) : 0 ≤ rowK t :=
  div_nonneg (mul_nonneg ht.le (mpRoot_pos t).le) (by positivity)

theorem row_area : Integrable rowK posLine ∧ (∫ t, rowK t ∂posLine) = π/2 - 1 := by
  let F := fun t : ℝ => mpRoot t + arctan (t/2)
  have hd (t : ℝ) : HasDerivAt F (rowK t) t := by
    have d := (hasDerivAt_arctan (t/2)).comp t ((hasDerivAt_id' t).div_const 2)
    have e := (((((hasDerivAt_id' t).pow 2).add_const 4).sqrt (by dsimp; positivity)).sub
      (hasDerivAt_id' t)).div_const 2
    convert e.add d using 1
    · rfl
    unfold rowK mpRoot
    simp only [Pi.pow_apply]
    field_simp
    ring_nf
    rw [sq_sqrt (by positivity : (0:ℝ) ≤ 4+t^2)]
    ring
  have hl : Tendsto F atTop (𝓝 (0+π/2)) := mpRoot_zero.add atan_half
  have hn := fun s (h : s ∈ Ioi (0:ℝ)) => row_positive s h
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) hn hl,?_⟩
  unfold posLine
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hn hl]
  have e : √(4:ℝ) = 2 := by nlinarith [sq_sqrt (by norm_num : (0:ℝ) ≤ 4),sqrt_nonneg 4]
  norm_num [F,mpRoot,e]

theorem omission_area : qc (fun x => 1/(2+x)) = 1-2/π := by
  let F := fun s : ℝ => (2/π)*(arctan s + 1/√(1+s^2))
  have hd (s : ℝ) (hs : s ∈ Ici (0:ℝ)) :
      HasDerivAt F (qw s * (1/(2+qx s))) s := by
    have hp : 0 ≤ s := hs
    have dr := (((hasDerivAt_id' s).pow 2).const_add 1).sqrt (by dsimp; positivity)
    have h := (hasDerivAt_arctan s).add ((hasDerivAt_const s (1:ℝ)).div dr (by dsimp; positivity))
    convert h.const_mul (2/π) using 1
    unfold qw qx
    norm_num [Pi.pow_apply]
    field_simp
    ring_nf
    have hx := sq_sqrt (by positivity : 0 ≤ 1+s^2)
    rw [show √(1+s^2)^4 = (1+s^2)^2 by rw [show (4:ℕ) = 2*2 from rfl,pow_mul,hx],
      show √(1+s^2)^3 = (1+s^2)*√(1+s^2) by rw [pow_succ,hx]]
    ring
  have htop : Tendsto (fun s : ℝ => √(1+s^2)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun s => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have h1 := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have hl : Tendsto F atTop (𝓝 ((2/π)*(π/2+0))) := by
    simpa only [F,one_div,Pi.inv_apply] using (h1.add htop.inv_tendsto_atTop).const_mul (2/π)
  unfold qc posLine
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' hd (fun s h => by
    have hs := (qx_range h).1
    unfold qw; positivity) hl]
  simp [F]

lemma floor_le_row {t : ℝ} (ht : 0 < t) : floorK t ≤ rowK t := by
  have h := mpRoot_pos t
  have e := mpRoot_eq t
  have h1 : t ≤ (t^2+4)*mpRoot t := by
    nlinarith only [congrArg (fun x => t*x) e,congrArg (fun x => mpRoot t*x) e,
      show 0 ≤ mpRoot t^3 by positivity,h]
  unfold floorK rowK
  rw [add_comm 4]
  field_simp
  nlinarith [mul_le_mul_of_nonneg_left h1 ht.le]

theorem row_coefficient :
    Tendsto (fun d => (∫ t, lowerK d t ∂posLine)/(π*alpha))
      (𝓝[>] 0) (𝓝 ((1-2/π)/(2*alpha))) := by
  have h : Tendsto (fun d => ∫ t, lowerK d t ∂posLine) (𝓝[>] 0)
      (𝓝 (∫ t, rowK t ∂posLine)) := by
    refine tendsto_integral_filter_of_dominated_convergence rowK ?_ ?_ row_area.1 ?_
    · refine Eventually.of_forall fun d => Measurable.aestronglyMeasurable ?_
      unfold lowerK floorK rowK mpRoot
      fun_prop
    · filter_upwards with d
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hh : 0 < t := ht
      have hn : 0 ≤ floorK t := by unfold floorK;positivity
      rw [lowerK,Real.norm_of_nonneg (le_max_of_le_left hn)]
      exact max_le (floor_le_row hh) (div_le_self (row_positive t hh)
        (le_add_of_nonneg_right (by positivity)))
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
      have hh : 0 < t := ht
      have hc : Continuous (fun d => lowerK d t) := by
        unfold lowerK
        fun_prop (disch:=intros; positivity)
      have e : lowerK 0 t = rowK t := by simp [lowerK,max_eq_right (floor_le_row hh)]
      have lim : Tendsto (fun d => lowerK d t) (𝓝[>] 0) (𝓝 (lowerK 0 t)) := hc.continuousWithinAt
      rwa [e] at lim
  rw [row_area.2] at h
  have ha := alpha_pos
  have e : (π/2-1)/(π*alpha) = (1-2/π)/(2*alpha) := by field_simp
  rw [← e]
  exact h.div_const _

end
end Polar

#print axioms Polar.atan_half
#print axioms Polar.floor_area
#print axioms Polar.row_positive
#print axioms Polar.row_area
#print axioms Polar.omission_area
#print axioms Polar.floor_le_row
#print axioms Polar.row_coefficient
