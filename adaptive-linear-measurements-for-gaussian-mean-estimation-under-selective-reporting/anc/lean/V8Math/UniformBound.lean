import V8Math.AxisParts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def UniformBound {X : Type*} (f : X → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ x, |f x| ≤ M

variable {X Y : Type*} {f g : X → ℝ}

theorem UniformBound.comp (hf : UniformBound f) (v : Y → X) :
    UniformBound (fun y => f (v y)) := by
  obtain ⟨M,hM,h⟩ := hf
  exact ⟨M,hM,fun y => h (v y)⟩

theorem UniformBound.const (c : ℝ) : UniformBound (fun _ : X => c) :=
  ⟨|c|,abs_nonneg _,fun _ => le_rfl⟩

theorem UniformBound.add (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun x => f x+g x) := by
  obtain ⟨M,hM,h⟩ := hf
  obtain ⟨N,hN,k⟩ := hg
  exact ⟨_,add_nonneg hM hN,fun x => (abs_add_le _ _).trans (add_le_add (h x) (k x))⟩

theorem UniformBound.sub (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun x => f x-g x) := by
  obtain ⟨M,hM,h⟩ := hf
  obtain ⟨N,hN,k⟩ := hg
  exact ⟨_,add_nonneg hM hN,fun x => (abs_sub _ _).trans (add_le_add (h x) (k x))⟩

theorem UniformBound.mul (hf : UniformBound f) (hg : UniformBound g) :
    UniformBound (fun x => f x*g x) := by
  obtain ⟨M,hM,h⟩ := hf
  obtain ⟨N,hN,k⟩ := hg
  refine ⟨_,mul_nonneg hM hN,fun x => ?_⟩
  rw [abs_mul]
  exact mul_le_mul (h x) (k x) (abs_nonneg _) hM

theorem UniformBound.sq (hf : UniformBound f) : UniformBound (fun x => f x ^ 2) := by
  simp_rw [pow_two]
  exact hf.mul hf

theorem UniformBound.div (hf : UniformBound f) {m : ℝ} (hm : 0 < m) (hg : ∀ x, m ≤ g x) :
    UniformBound (fun x => f x / g x) := by
  obtain ⟨M,hM,h⟩ := hf
  refine ⟨M/m,by positivity,fun x => ?_⟩
  rw [abs_div,abs_of_pos (hm.trans_le (hg x))]
  exact (div_le_div_of_nonneg_right (h x) (hm.trans_le (hg x)).le).trans
    (div_le_div_of_nonneg_left hM hm (hg x))

theorem UniformBound.exp (hf : UniformBound f) : UniformBound (fun x => Real.exp (f x)) := by
  obtain ⟨M,_,h⟩ := hf
  exact ⟨Real.exp M,(Real.exp_pos _).le,fun x => by
    rw [abs_of_pos (Real.exp_pos _)]
    exact Real.exp_le_exp.mpr (le_trans (le_abs_self _) (h x))⟩

theorem UniformBound.log (hf : UniformBound f) {m : ℝ} (hm : 0 < m) (hl : ∀ x, m ≤ f x) :
    UniformBound (fun x => Real.log (f x)) := by
  obtain ⟨M,_,h⟩ := hf
  refine ⟨|Real.log m| + |Real.log M|,by positivity,fun x => ?_⟩
  have h1 := Real.log_le_log hm (hl x)
  have h2 := Real.log_le_log (hm.trans_le (hl x)) ((le_abs_self _).trans (h x))
  exact abs_le.mpr ⟨by linarith [neg_le_abs (Real.log m),abs_nonneg (Real.log M)],
    by linarith [le_abs_self (Real.log M),abs_nonneg (Real.log m)]⟩

theorem UniformBound.sum {ι : Type*} [Fintype ι] {u : ι → X → ℝ}
    (h : ∀ i, UniformBound (u i)) : UniformBound (fun x => ∑ i, u i x) := by
  unfold UniformBound at h
  choose M hM h using h
  exact ⟨∑ i, M i,Finset.sum_nonneg (fun i _ => hM i),
    fun x => (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => h i x)⟩

theorem UniformBound.integrable [MeasurableSpace X] (hf : UniformBound f) (mf : Measurable f)
    {μ : Measure X} [IsFiniteMeasure μ] : Integrable f μ := by
  obtain ⟨M,_,h⟩ := hf
  exact Integrable.of_bound mf.aestronglyMeasurable M (ae_of_all _ fun x => h x)

theorem UniformBound.mul_integrable [MeasurableSpace X] (hf : UniformBound f) (mf : Measurable f)
    {μ : Measure X} (hg : Integrable g μ) : Integrable (fun x => g x*f x) μ := by
  obtain ⟨M,_,h⟩ := hf
  exact hg.mul_bdd mf.aestronglyMeasurable (c := M) (ae_of_all _ fun x => h x)

end
end V8.RealModel
