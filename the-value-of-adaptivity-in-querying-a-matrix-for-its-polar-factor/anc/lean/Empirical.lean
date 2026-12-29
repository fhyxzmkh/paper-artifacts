import Typical
import QuarterLaw
import Mathlib.Topology.ContinuousMap.Weierstrass
open Real Filter Topology Finset
namespace Polar
noncomputable section

def empirical (f : ℝ → ℝ) (x : Draw) :=
  (∑ i, f (sv (Matrix.of x.2) i)) / dim x.1

lemma emp_add (f g : ℝ → ℝ) (x : Draw) :
    empirical (fun s => f s + g s) x = empirical f x + empirical g x := by
  simp [empirical,Finset.sum_add_distrib,add_div]

lemma emp_scale (a : ℝ) (f : ℝ → ℝ) (x : Draw) :
    empirical (fun s => a*f s) x = a * empirical f x := by
  simp [empirical,← Finset.mul_sum,mul_div_assoc]

lemma emp_const (a : ℝ) (x : Draw) : empirical (fun _ => a) x = a := by
  simp [empirical,dim]
  field_simp

lemma emp_mono (x : Draw) {f g : ℝ → ℝ} (h : ∀ s : ℝ, 0 ≤ s → f s ≤ g s) :
    empirical f x ≤ empirical g x :=
  div_le_div_of_nonneg_right (sum_le_sum fun _ _ => h _ (sqrt_nonneg _)) (dim_pos _).le

lemma emp_close (x : Draw) {f g : ℝ → ℝ} {e : ℝ}
    (h : ∀ s : ℝ, 0 ≤ s → |f s - g s| ≤ e) :
    |empirical f x - empirical g x| ≤ e := by
  have l := emp_mono x (f:=f) (g:=fun s => g s + e) (fun s hs => by linarith [(abs_le.mp (h s hs)).2])
  have r := emp_mono x (f:=g) (g:=fun s => f s + e) (fun s hs => by linarith [(abs_le.mp (h s hs)).1])
  rw [emp_add g (fun _ => e),emp_const] at l
  rw [emp_add f (fun _ => e),emp_const] at r
  exact abs_le.mpr ⟨by linarith,by linarith⟩

def Test (f : ℝ → ℝ) : Prop :=
  Continuous f ∧ Tendsto (empirical f) typical (𝓝 (qc f))

lemma test_const (a : ℝ) : Test (fun _ => a) := by
  refine ⟨continuous_const,?_⟩
  rw [qc_const,show empirical (fun _ => a) = fun _ => a from funext (emp_const a)]
  exact tendsto_const_nhds

lemma test_add {f g : ℝ → ℝ} (hf : Test f) (hg : Test g) :
    Test (fun s => f s + g s) := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [qc_add hf.1 hg.1,show empirical (fun s => f s + g s) = _ from funext (emp_add f g)]
  exact hf.2.add hg.2

lemma test_scale (a : ℝ) {f : ℝ → ℝ} (hf : Test f) : Test (fun s => a*f s) := by
  refine ⟨continuous_const.mul hf.1,?_⟩
  rw [qc_scale,show empirical (fun s => a*f s) = _ from funext (emp_scale a f)]
  exact hf.2.const_mul _

lemma test_approx {f : ℝ → ℝ} (hf : Continuous f)
    (app : ∀ ε : ℝ, 0 < ε → ∃ g : ℝ → ℝ, Test g ∧
      ∀ s, 0 ≤ s → |g s-f s| ≤ ε) : Test f := by
  refine ⟨hf,Metric.tendsto_nhds.mpr ?_⟩
  intro ε he
  obtain ⟨g,hg,ha⟩ := app (ε/4) (by positivity)
  have l := qc_close hg.1 hf (fun s hs => ha s hs.1)
  filter_upwards [Metric.tendsto_nhds.mp hg.2 (ε/4) (by positivity)] with x hx
  rw [Real.dist_eq] at hx ⊢
  have e := emp_close x ha
  rw [abs_lt] at hx ⊢
  constructor <;> linarith [(abs_le.mp l).1,(abs_le.mp l).2,(abs_le.mp e).1,(abs_le.mp e).2]

lemma axis_test {t : ℝ} (ht : 0 < t) : Test (fun s => t/(t^2+s^2)) := by
  refine ⟨by fun_prop (disch:=intros; positivity),?_⟩
  have e : empirical (fun s => t/(t^2+s^2)) = sampleAxis t := by
    ext x
    unfold empirical sampleAxis rsum
    rw [res_spectral ht,Finset.mul_sum]
    simp only [mul_one_div]
  rw [e,qc_axis ht]
  exact typical_axis ht

end
end Polar

#print axioms Polar.emp_add
#print axioms Polar.emp_scale
#print axioms Polar.emp_const
#print axioms Polar.emp_mono
#print axioms Polar.emp_close
#print axioms Polar.test_const
#print axioms Polar.test_add
#print axioms Polar.test_scale
#print axioms Polar.test_approx
#print axioms Polar.axis_test
