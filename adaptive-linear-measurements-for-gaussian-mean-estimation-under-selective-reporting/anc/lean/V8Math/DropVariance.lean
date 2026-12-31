import V8Math.ScoreKernel

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def dropMean (p : ℝ) := 1/√(1-p^2)-1
def flatDrop (p y : ℝ) := scoreDrop p (√p*y)^2
def dropFluctuation (p y : ℝ) := flatDrop p y - dropMean p

variable {p : ℝ}

theorem scoreDrop_second (hp : p ∈ Icc (0:ℝ) (1/2)) :
    (∫ y, flatDrop p y ∂standardG) = dropMean p := by
  have hc : Continuous (fun y => scoreKernel p (√p*y)) :=
    (scoreKernel_cont p).comp (continuous_const.mul continuous_id)
  have hk : MemLp (fun y => scoreKernel p (√p*y)) 2 standardG := by
    apply MemLp.of_bound hc.aestronglyMeasurable 2
    exact ae_of_all _ fun y => by
      rw [Real.norm_of_nonneg (scoreKernel_bound hp.2 _).1]
      exact (scoreKernel_bound hp.2 _).2
  have he (y : ℝ) : flatDrop p y = (1*(1:ℝ)+(-1)*scoreKernel p (√p*y))^2 := by
    rw [flatDrop,scoreDrop]
    ring
  simp_rw [he]
  rw [gaussian_square_mix (memLp_const 1) hk,scoreKernel_second hp]
  simp only [one_pow,integral_const,probReal_univ,one_smul,mul_one,one_mul,scoreKernel_mean hp,
    dropMean]
  ring

theorem dropMean_bound (hp : p ∈ Icc (0:ℝ) (1/2)) :
    0 ≤ dropMean p ∧ dropMean p ≤ 0.62*p^2 := by
  obtain ⟨hl,hu⟩ := hp
  have hx : 0 ≤ p^2 := sq_nonneg _
  have he : p^2 ≤ 1/4 := by nlinarith
  have hd : 0 < √(1-p^2) := Real.sqrt_pos_of_pos (by linarith)
  have he2 : 1 ≤ (1+0.62*p^2)^2*(1-p^2) := by
    have h1 : 0 ≤ 0.24-0.8556*p^2-0.3844*(p^2)^2 := by
      linarith only [he,pow_le_pow_left₀ hx he 2]
    linarith only [mul_nonneg hx h1]
  rw [dropMean]
  constructor
  · rw [sub_nonneg,le_div_iff₀ hd,one_mul,Real.sqrt_le_one]
    linarith
  · rw [sub_le_iff_le_add,div_le_iff₀ hd,add_comm]
    apply le_of_sq_le_sq _ (by positivity)
    rw [one_pow,mul_pow,Real.sq_sqrt (by linarith)]
    exact he2

theorem flatDrop_range (hp : p ≤ 1/2) (y : ℝ) : flatDrop p y ∈ Icc (0:ℝ) 1 := by
  refine ⟨sq_nonneg _,?_⟩
  simpa only [sq_abs,one_pow,flatDrop] using
    pow_le_pow_left₀ (abs_nonneg _) (scoreDrop_bound hp (√p*y)) 2

theorem flatDrop_cont (p : ℝ) : Continuous (flatDrop p) :=
  ((scoreDrop_cont p).comp (continuous_const.mul continuous_id)).pow 2

theorem flatDrop_lp (hp : p ≤ 1/2) : MemLp (flatDrop p) 2 standardG :=
  MemLp.of_bound (flatDrop_cont p).aestronglyMeasurable 1 (ae_of_all _ fun y => by
    rw [Real.norm_of_nonneg (flatDrop_range hp _).1]
    exact (flatDrop_range hp y).2)

theorem dropFluctuation_lp (hp : p ≤ 1/2) : MemLp (dropFluctuation p) 2 standardG :=
  (flatDrop_lp hp).sub (memLp_const (dropMean p))

theorem dropFluctuation_centered (hp : p ∈ Icc (0:ℝ) (1/2)) :
    normalCoeff (dropFluctuation_lp hp.2) 0 = 0 ∧ normalCoeff (dropFluctuation_lp hp.2) 1 = 0 := by
  apply gaussian_even_centered (dropFluctuation_lp hp.2) ((flatDrop_cont _).measurable.sub_const _)
  · unfold dropFluctuation
    rw [integral_sub ((flatDrop_lp hp.2).integrable (by norm_num)) (integrable_const _),
      scoreDrop_second hp,integral_const,probReal_univ,one_smul,sub_self]
  · intro x
    simp only [dropFluctuation,flatDrop,mul_neg,scoreDrop_even]

theorem dropFluctuation_second (hp : p ∈ Icc (0:ℝ) (1/2)) :
    gNorm (dropFluctuation p)^2 ≤ 0.62*p^2 := by
  have h := flatDrop_lp hp.2
  have hi := h.integrable (by norm_num)
  have he (x : ℝ) : dropFluctuation p x ^2 =
      (flatDrop p x ^2 - 2*dropMean p*flatDrop p x) + dropMean p^2 := by
    rw [dropFluctuation];ring
  have h1 := integral_mono h.integrable_sq hi (fun y =>
    pow_le_of_le_one (flatDrop_range hp.2 y).1 (flatDrop_range hp.2 y).2 (by decide : 2 ≠ 0))
  have h2 : Integrable (fun x => flatDrop p x ^ 2 - 2*dropMean p*flatDrop p x) standardG :=
    h.integrable_sq.sub (hi.const_mul _)
  rw [gNorm_sq]
  simp_rw [he]
  rw [integral_add h2 (integrable_const _),integral_sub h.integrable_sq (hi.const_mul _),
    integral_const_mul,integral_const,probReal_univ,one_smul]
  rw [scoreDrop_second hp] at h1 ⊢
  linarith only [h1,(dropMean_bound hp).2,sq_nonneg (dropMean p)]

end
end V8.RealModel
