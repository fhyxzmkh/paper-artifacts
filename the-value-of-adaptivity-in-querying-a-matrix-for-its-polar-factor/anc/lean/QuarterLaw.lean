import Spectral
open Real MeasureTheory Filter Topology Set
namespace Polar
noncomputable section

/-- x = 2s / sqrt(1+s^2), on the positive half-line. -/
def qx (s : ℝ) := 2*s / √(1+s^2)
def qw (s : ℝ) := (4/π) / (1+s^2)^2
def qc (f : ℝ → ℝ) := ∫ s, qw s * f (qx s) ∂posLine

lemma cq : Continuous qx := by unfold qx; fun_prop (disch:=intros; positivity)
lemma cw : Continuous qw := by unfold qw; fun_prop (disch:=intros; positivity)

lemma qx_range {s : ℝ} (hs : 0 < s) : qx s ∈ Icc (0:ℝ) 2 := by
  refine ⟨by unfold qx; positivity,?_⟩
  rw [qx,div_le_iff₀ (by positivity)]
  exact mul_le_mul_of_nonneg_left (le_sqrt_of_sq_le (by linarith)) (by norm_num)

lemma qw_unit : Integrable qw posLine ∧ (∫ s, qw s ∂posLine) = 1 := by
  let F := fun s : ℝ => (2/π) * (arctan s + s/(1+s^2))
  have hd (s : ℝ) : HasDerivAt F (qw s) s := by
    have h := (hasDerivAt_arctan s).add ((hasDerivAt_id' s).div
      (((hasDerivAt_id' s).pow 2).const_add 1) (by dsimp; positivity))
    convert h.const_mul (2/π) using 1
    unfold qw
    simp only [Pi.pow_apply]
    field_simp
    ring
  have hz : Tendsto (fun s : ℝ => s/(1+s^2)) atTop (𝓝 0) := by
    refine squeeze_zero' ?_ ?_ (tendsto_inv_atTop_zero (𝕜:=ℝ))
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs; positivity
    · filter_upwards [eventually_gt_atTop (0:ℝ)] with s hs
      field_simp
      linarith
  have hl := ((tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds).add hz).const_mul (2/π)
  have hn (s : ℝ) (_ : s ∈ Ioi (0:ℝ)) : 0 ≤ qw s := by unfold qw; positivity
  have hh : Tendsto F atTop (𝓝 (2/π * (π/2+0))) := hl
  refine ⟨integrableOn_Ioi_deriv_of_nonneg' (fun s _ => hd s) hn hh,?_⟩
  unfold posLine
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hn hh]
  simp [F]

lemma qc_first : qc (fun x => x) = 8/(3*π) := by
  let F := fun s : ℝ => -(8/(3*π)) * (√(1+s^2))⁻¹^3
  have hd (s : ℝ) : HasDerivAt F (qw s * qx s) s := by
    have dr := (((hasDerivAt_id' s).pow 2).const_add 1).sqrt (by dsimp; positivity)
    have h := (dr.inv (by dsimp; positivity)).pow 3
    convert h.const_mul (-(8/(3*π))) using 1
    unfold qw qx
    norm_num [Pi.pow_apply,Pi.inv_apply,inv_pow,sq_sqrt (by positivity : 0 ≤ 1+s^2)]
    field_simp
    ring
  have htop : Tendsto (fun s : ℝ => √(1+s^2)) atTop atTop :=
    tendsto_sqrt_atTop.comp (tendsto_atTop_mono (fun s => le_add_of_nonneg_left zero_le_one)
      (tendsto_pow_atTop (by decide : 2 ≠ 0)))
  have hz : Tendsto F atTop (𝓝 0) := by
    simpa [F] using (htop.inv_tendsto_atTop.pow 3).const_mul (-(8/(3*π)))
  have hn (s : ℝ) (hs : s ∈ Ioi (0:ℝ)) : 0 ≤ qw s * qx s :=
    mul_nonneg (by unfold qw; positivity) (qx_range hs).1
  unfold qc posLine
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s) hn hz]
  simp [F]

lemma qc_axis {t : ℝ} (ht : 0 < t) :
    qc (fun x => t/(t^2+x^2)) = mpRoot t := by
  let a := √(t^2+4)
  have ha : 0 < a := by unfold a; positivity
  have ha2 : a^2 = t^2+4 := sq_sqrt (by positivity)
  let F := fun s : ℝ => (a * arctan (s*(a/t)) - t * arctan s)/π
  have hd (s : ℝ) : HasDerivAt F (qw s * (t/(t^2+qx s^2))) s := by
    have d := ((hasDerivAt_arctan (s*(a/t))).comp s ((hasDerivAt_id' s).mul_const (a/t))).const_mul a
    have h := (d.sub ((hasDerivAt_arctan s).const_mul t)).div_const π
    convert h using 1
    · rfl
    unfold qw qx
    simp only [div_pow,mul_pow,sq_sqrt (by positivity : 0 ≤ 1+s^2)]
    field_simp
    rw [ha2]
    ring
  have h1 := tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds
  have h2 : Tendsto (fun s : ℝ => s*(a/t)) atTop atTop :=
    tendsto_id.atTop_mul_const (by positivity)
  have hz : Tendsto F atTop (𝓝 ((a*(π/2)-t*(π/2))/π)) :=
    (((h1.comp h2).const_mul a).sub (h1.const_mul t)).div_const π
  unfold qc posLine
  rw [integral_Ioi_of_hasDerivAt_of_nonneg' (fun s _ => hd s)
    (fun _ _ => by unfold qw; positivity) hz]
  change _ = (a-t)/2
  simp only [F,zero_mul,arctan_zero,mul_zero,sub_zero,zero_div]
  field_simp

lemma qc_int {f : ℝ → ℝ} (hc : Continuous f) :
    Integrable (fun s => qw s * f (qx s)) posLine := by
  obtain ⟨C,hC⟩ := (isCompact_Icc (a:=(0:ℝ)) (b:=2)).exists_bound_of_continuousOn hc.continuousOn
  refine (qw_unit.1.mul_const C).mono' (cw.mul (hc.comp cq)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  change ‖qw s * f (qx s)‖ ≤ _
  rw [norm_mul,Real.norm_of_nonneg (by unfold qw; positivity : 0 ≤ qw s)]
  exact mul_le_mul_of_nonneg_left (hC _ (qx_range hs)) (by unfold qw; positivity)

lemma qc_mono {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g)
    (h : ∀ s ∈ Icc (0:ℝ) 2, f s ≤ g s) : qc f ≤ qc g := by
  apply integral_mono_ae (qc_int hf) (qc_int hg)
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  exact mul_le_mul_of_nonneg_left (h _ (qx_range hs)) (by unfold qw; positivity)

lemma qc_add {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) :
    qc (fun x => f x + g x) = qc f + qc g := by
  unfold qc
  simp only [mul_add]
  rw [integral_add (qc_int hf) (qc_int hg)]

lemma qc_scale (a : ℝ) (f : ℝ → ℝ) : qc (fun x => a*f x) = a*qc f := by
  unfold qc
  simp_rw [mul_left_comm _ a]
  rw [integral_const_mul]

lemma qc_const (a : ℝ) : qc (fun _ => a) = a := by
  rw [qc,integral_mul_const,qw_unit.2,one_mul]

lemma qc_close {f g : ℝ → ℝ} (hf : Continuous f) (hg : Continuous g) {e : ℝ}
    (h : ∀ s ∈ Icc (0:ℝ) 2, |f s-g s| ≤ e) : |qc f - qc g| ≤ e := by
  have l := qc_mono hf (hg.add (continuous_const (y:=e)))
    (fun s hs => by change f s ≤ g s + e; linarith [(abs_le.mp (h s hs)).2])
  have r := qc_mono hg (hf.add (continuous_const (y:=e)))
    (fun s hs => by change g s ≤ f s + e; linarith [(abs_le.mp (h s hs)).1])
  change qc f ≤ qc (fun x => g x + e) at l
  change qc g ≤ qc (fun x => f x + e) at r
  rw [qc_add hg continuous_const,qc_const] at l
  rw [qc_add hf continuous_const,qc_const] at r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

end
end Polar

#print axioms Polar.cq
#print axioms Polar.cw
#print axioms Polar.qx_range
#print axioms Polar.qw_unit
#print axioms Polar.qc_first
#print axioms Polar.qc_axis
#print axioms Polar.qc_int
#print axioms Polar.qc_mono
#print axioms Polar.qc_add
#print axioms Polar.qc_scale
#print axioms Polar.qc_const
#print axioms Polar.qc_close
