import NuclearTails
import ProbeNet
open Real Filter Topology Finset MeasureTheory
namespace Polar
noncomputable section

def scaledClass (n : ℕ) (ε : ℝ) : Set (Input n) :=
  {x | 0 < nucMean x ∧ ∀ f : Probe,
    |empirical (fun s => f.f ((alpha/nucMean x)*s)) ⟨n,x⟩ - qc f.f| ≤ ε}

lemma clip_err (x : Draw) (f : Probe) :
    |empirical f.f x - empirical (fun s => f.f (clip s)) x| ≤ obs x - empirical clip x := by
  unfold empirical
  change _ ≤ (∑ i, sv (Matrix.of x.2) i)/dim x.1 - _
  rw [← sub_div,← sub_div,abs_div,abs_of_pos (dim_pos _),
    ← sum_sub_distrib,← sum_sub_distrib]
  apply div_le_div_of_nonneg_right _ (dim_pos _).le
  apply (abs_sum_le_sum_abs _ _).trans
  apply sum_le_sum
  intro i _
  apply (f.lip _ _).trans
  exact le_of_eq (abs_of_nonneg (sub_nonneg.mpr (min_le_left _ _)))

lemma scale_err (x : Draw) (hx : 0 < obs x) (f : Probe) :
    |empirical (fun s => f.f ((alpha/obs x)*s)) x - empirical f.f x| ≤
      |obs x - alpha| := by
  unfold empirical
  rw [← sub_div,abs_div,abs_of_pos (dim_pos _),← sum_sub_distrib]
  apply (div_le_div_of_nonneg_right ((abs_sum_le_sum_abs _ _).trans
    (sum_le_sum fun i _ => f.lip _ _)) (dim_pos _).le).trans
  have h (s : ℝ) (hs : 0 ≤ s) : |alpha/obs x*s - s| = |alpha/obs x-1| * s := by
    rw [show alpha/obs x*s - s = (alpha/obs x-1)*s by ring,abs_mul,abs_of_nonneg hs]
  simp_rw [h _ (sv_nn x _)]
  rw [← Finset.mul_sum,mul_div_assoc]
  change |alpha/obs x-1| * obs x ≤ _
  calc
    _ = |(alpha/obs x-1)*obs x| := by rw [abs_mul,abs_of_pos hx]
    _ ≤ |obs x-alpha| := by rw [sub_mul,div_mul_cancel₀ _ hx.ne',one_mul,abs_sub_comm]

lemma uniform_clip {ε : ℝ} (he : 0 < ε) : ∀ᶠ x in typical, ∀ f : Probe,
    |empirical (fun s => f.f (clip s)) x - qc f.f| ≤ ε := by
  obtain ⟨T,hT,hg⟩ := finite_net (show 0 < ε/4 by positivity)
  let := hT.fintype
  have hv : ∀ᶠ x in typical, ∀ g : T,
      |empirical (fun s => g.val.f (clip s)) x - qc g.val.f| < ε/4 := by
    apply eventually_all.mpr
    intro g
    simpa only [Real.dist_eq] using
      Metric.tendsto_nhds.mp (clipped_lim (probe_cont g.val)) (ε/4) (by positivity)
  filter_upwards [hv] with x hx
  intro f
  obtain ⟨g,hm,hfg⟩ := hg f
  have h1 := emp_close x (f:=fun s => f.f (clip s)) (g:=fun s => g.f (clip s))
    (e:=ε/4) (fun s hs => hfg _ ⟨le_min hs (by norm_num),min_le_right _ _⟩)
  have h2 := qc_close (probe_cont f) (probe_cont g) hfg
  have h3 : |empirical (fun s => g.f (clip s)) x - qc g.f| < ε/4 := hx ⟨g,hm⟩
  rw [abs_le] at h1 h2 ⊢
  rw [abs_lt] at h3
  constructor <;> linarith

theorem typical_class {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ x : Draw in typical, x.2 ∈ scaledClass x.1 ε := by
  filter_upwards [uniform_clip (show 0 < ε/5 by positivity),
    Metric.tendsto_nhds.mp typical_nuclear (ε/5) (by positivity),
    Metric.tendsto_nhds.mp clipped_mean (ε/5) (by positivity),
    typical_nuclear.eventually (lt_mem_nhds alpha_pos)] with x hu hn hc hp
  rw [Real.dist_eq,abs_lt] at hn hc
  refine ⟨hp,fun f => ?_⟩
  have h1 := clip_err x f
  have h2 := (scale_err x hp f).trans_lt (abs_lt.mpr hn)
  have h3 := hu f
  change |empirical (fun s => f.f ((alpha/obs x)*s)) x - qc f.f| ≤ ε
  rw [abs_le] at h1 h3 ⊢
  rw [abs_lt] at h2
  constructor <;> linarith

end
end Polar

#print axioms Polar.clip_err
#print axioms Polar.scale_err
#print axioms Polar.uniform_clip
#print axioms Polar.typical_class
