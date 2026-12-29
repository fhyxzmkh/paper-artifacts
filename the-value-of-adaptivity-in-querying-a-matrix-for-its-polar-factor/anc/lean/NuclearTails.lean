import CompactLaw
open Real Filter Topology Finset MeasureTheory
namespace Polar
noncomputable section

def alpha : ℝ := 8/(3*π)
lemma alpha_pos : 0 < alpha := by unfold alpha; positivity

lemma qc_clip {f : ℝ → ℝ} :
    qc (fun s => f (clip |s|)) = qc f := by
  apply integral_congr_ae
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with s hs
  have h := qx_range hs
  rw [abs_of_nonneg h.1,clip,min_eq_left h.2]

lemma sv_nn (x : Draw) (i : Fin (x.1+1)) : 0 ≤ sv (Matrix.of x.2) i := sqrt_nonneg _

lemma clipped_lim {f : ℝ → ℝ} (hf : Continuous f) :
    Tendsto (empirical (fun s => f (clip s))) typical (𝓝 (qc f)) := by
  have h := (clipped_test hf).2
  have he : empirical (fun s => f (clip |s|)) = empirical (fun s => f (clip s)) := by
    ext x
    unfold empirical
    simp_rw [abs_of_nonneg (sv_nn x _)]
  rw [he,qc_clip] at h
  exact h

def obs (x : Draw) := nucMean x.2
lemma clipped_mean : Tendsto (empirical clip) typical (𝓝 alpha) := by
  have h := clipped_lim (f:=fun s => s) continuous_id
  rw [qc_first] at h
  exact h

lemma obs_lower (ε : ℝ) (he : 0 < ε) : ∀ᶠ x in typical, alpha-ε < obs x := by
  filter_upwards [clipped_mean.eventually (lt_mem_nhds (show alpha-ε < alpha by linarith))] with x hx
  exact lt_of_lt_of_le hx (emp_mono x (f:=clip) (g:=fun s => s) fun s _ => min_le_left _ _)

/-- A nonnegative sequence which asymptotically attains its first-moment
lower bound cannot lose mass to the upper tail. -/
theorem obs_upper (ε : ℝ) (he : 0 < ε) : ∀ᶠ x in typical, obs x < alpha+ε := by
  intro δ hd
  let a := δ*ε/4
  have ha : 0 < a := by unfold a; positivity
  have hp := alpha_pos
  have lower : ∀ᶠ n in atTop, Exceptional {x : Input n | alpha-a < nucMean x} (a/alpha) :=
    obs_lower a ha _ (div_pos ha hp)
  have upper : ∀ᶠ n in atTop, (∫ x, nucMean x ∂ensemble n) < alpha+a :=
    gaussian_nuclear_mean.eventually (gt_mem_nhds (show alpha < alpha+a by linarith))
  filter_upwards [lower,upper] with n hn hu
  obtain ⟨b,ib,hb,hc,hi⟩ := hn
  let g := fun x : Input n => nucMean x - (alpha-a) + alpha*b x
  have ig : Integrable g (ensemble n) :=
    ((nuc_integrable n).sub (integrable_const _)).add (ib.const_mul alpha)
  refine ⟨fun x => g x / ε,ig.div_const _,?_,?_,?_⟩
  · intro x
    apply div_nonneg _ he.le
    unfold g
    by_cases h : alpha-a < nucMean x
    · exact add_nonneg (by linarith) (mul_nonneg hp.le (hb _))
    · have hw := hc x h
      linarith [mul_le_mul_of_nonneg_left hw hp.le,(nuc_bounds x).1]
  · intro x hx
    change ¬ nucMean x < alpha+ε at hx
    rw [le_div_iff₀ he]
    unfold g
    linarith [mul_nonneg hp.le (hb x)]
  · rw [integral_div,div_le_iff₀ he]
    have hs : Integrable (fun x => nucMean x - (alpha-a)) (ensemble n) :=
      (nuc_integrable n).sub (integrable_const _)
    unfold g
    rw [integral_add hs (ib.const_mul _),integral_sub (nuc_integrable n) (integrable_const _),
        integral_const_mul]
    simp only [integral_const,probReal_univ,one_smul]
    rw [le_div_iff₀ hp] at hi
    have eq : δ*ε = 4*a := by unfold a;ring
    linarith

theorem typical_nuclear : Tendsto obs typical (𝓝 alpha) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  filter_upwards [obs_lower ε he,obs_upper ε he] with x h g
  rw [Real.dist_eq,abs_lt]
  constructor <;> linarith

end
end Polar

#print axioms Polar.alpha_pos
#print axioms Polar.qc_clip
#print axioms Polar.sv_nn
#print axioms Polar.clipped_lim
#print axioms Polar.clipped_mean
#print axioms Polar.obs_lower
#print axioms Polar.obs_upper
#print axioms Polar.typical_nuclear
