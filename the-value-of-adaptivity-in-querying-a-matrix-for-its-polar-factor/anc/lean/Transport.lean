import Decoder
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.FunProp

open MeasureTheory InnerProductSpace Filter Topology Real
namespace Polar
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Quantile functions on a common probability space. In shared singular
frames, c is the diagonal of the chosen contraction, evaluated at the
same quantile. It can depend on both spectra. -/
theorem quantile_transfer {x y r c : Ω → ℝ} {ε δ : ℝ}
    (ix : Integrable x μ) (iy : Integrable y μ) (ir : Integrable r μ)
    (mc : AEStronglyMeasurable c μ) (hc : ∀ᵐ w ∂μ, ‖c w‖ ≤ 1)
    (hx : (∫ w, |x w-r w| ∂μ) ≤ ε) (hy : (∫ w, |y w-r w| ∂μ) ≤ δ) :
    (∫ w, |x w-y w| ∂μ) ≤ ε+δ ∧
    |(∫ w, c w*x w ∂μ) - ∫ w, c w*y w ∂μ| ≤ ε+δ := by
  have hdist : (∫ w, |x w-y w| ∂μ) ≤ ε+δ := by
    refine (integral_mono (ix.sub iy).abs ((ix.sub ir).abs.add (iy.sub ir).abs)
      (fun w => ?_)).trans ?_
    · simp only [Pi.sub_apply,Pi.add_apply]
      exact abs_sub_le _ _ _ |>.trans_eq (by rw [abs_sub_comm (r w) (y w)])
    · simp only [Pi.add_apply]
      rw [integral_add (ix.sub ir).abs (iy.sub ir).abs]
      exact add_le_add hx hy
  refine ⟨hdist,?_⟩
  rw [← integral_sub (ix.bdd_mul mc hc) (iy.bdd_mul mc hc), ← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm _).trans
  refine (integral_mono_ae ((ix.bdd_mul mc hc).sub (iy.bdd_mul mc hc)).norm
    (ix.sub iy).abs ?_).trans hdist
  filter_upwards [hc] with w hw
  simp only [Pi.sub_apply,← mul_sub,norm_mul]
  simpa using mul_le_mul_of_nonneg_right hw (norm_nonneg (x w-y w))

/-- A normalized Frobenius Hilbert space. The Gaussian observation v is
decoded with penalty b. The perturbed observation w uses penalty a.
η^4 is the spectral tolerance. -/
theorem good_event_transfer {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {K C : Set H} {x y G Δ w v Y : H} {a b c L η : ℝ}
    (hK : Convex ℝ K) (hC : Convex ℝ C)
    (hx : x ∈ C) (hy : y ∈ C)
    (proj : ‖Y-x‖ = ⨅ z : C, ‖Y-(z : H)‖)
    (ran : ⟪Y-y,x-y⟫_ℝ = ⟪Δ,x-y⟫_ℝ)
    (dual : ⟪Δ,x-y⟫_ℝ ≤ L^2*η^4)
    (ha : 0 < a) (hc : 0 < c) (hl : 0 ≤ L)
    (he : 0 < η) (he1 : η ≤ 1)
    (pen : c*η ≤ b) (diff : |a-b| ≤ 2*η*η^4)
    (hw : Optimal K x a w) (hv : Optimal K y b v)
    (bw : ‖w‖ ≤ 1) (bg : ‖G‖ ≤ 2) (direct : |⟪Δ,w⟫_ℝ| ≤ 2*η^4) :
    ⟪G,v⟫_ℝ - ⟪G+Δ,w⟫_ℝ ≤ (2 + 2*((L+2)/c))*η := by
  have hat := clipped_projection Y x y Δ hC hx hy proj ran dual
  have hat' : ‖x-y‖ ≤ L*η^2 := by
    have heq : ‖x-y‖^2 ≤ (L*η^2)^2 := by rw [mul_pow,← pow_mul];exact hat
    nlinarith only [heq,norm_nonneg (x-y),show 0 ≤ L*η^2 by positivity]
  have hb : 0 < b := lt_of_lt_of_le (by positivity) pen
  have hh := decoder_stability ha hb hK hw hv
  have hdiff := mul_le_mul diff bw (norm_nonneg _) (by positivity)
  have heq : η^4 ≤ η := pow_le_of_le_one he.le he1 (by decide)
  have hd : ‖w-v‖ ≤ (L+2)/c * η := by
    apply le_of_mul_le_mul_left _ (mul_pos hc he)
    calc
      _ ≤ b * ‖w-v‖ := mul_le_mul_of_nonneg_right pen (norm_nonneg _)
      _ ≤ _ := hh
      _ ≤ L*η^2+2*η*η^4*1 := add_le_add hat' hdiff
      _ ≤ L*η^2+2*η*η*1 := by
        exact add_le_add_right (mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_left heq (by positivity)) zero_le_one) _
      _ = _ := by field_simp
  have hbound := (abs_real_inner_le_norm G (w-v)).trans
    (mul_le_mul bg hd (norm_nonneg _) (by norm_num))
  rw [inner_sub_right] at hbound
  rw [inner_add_left]
  linarith only [(abs_le.mp direct).1,(abs_le.mp hbound).1,heq]

/-- Passing from a coupled comparison to the worst-case risk. A common
tail envelope may depend on the input but its integral bound is uniform.
The expected pairing lower bound is for the Gaussian reference action. -/
theorem worst_case_transfer {I : Type*} [Nonempty I] [IsProbabilityMeasure μ]
    (actual ref tail : I → Ω → ℝ)
    {α base penalty gap bad : ℝ} (hα : 0 < α)
    (ia : ∀ i, Integrable (actual i) μ)
    (ir : ∀ i, Integrable (ref i) μ)
    (it : ∀ i, Integrable (tail i) μ)
    (comp : ∀ i, ∀ᵐ w ∂μ, ref i w - actual i w ≤ gap + tail i w)
    (small : ∀ i, (∫ w, tail i w ∂μ) ≤ bad)
    (gain : ∀ i, base - penalty ≤ ∫ w, ref i w ∂μ) :
    (⨆ i, 1 - (∫ w, actual i w ∂μ) / α) ≤
      1 - base/α + (penalty + gap + bad)/α := by
  apply ciSup_le
  intro i
  have h := integral_mono_ae ((ir i).sub (ia i)) ((integrable_const gap).add (it i)) (comp i)
  simp only [Pi.add_apply,Pi.sub_apply] at h
  rw [integral_sub (ir i) (ia i),integral_add (integrable_const gap) (it i)] at h
  simp only [integral_const,probReal_univ,one_smul] at h
  field_simp
  linarith only [h,small i,gain i]

/-- Squeezing the transfer error uniformly over a sequence of spaces. -/
theorem transfer_limit {ι : Type*} {l : Filter ι} {δ loss benchmark low high : ι → ℝ}
    (hd : Tendsto δ l (𝓝 0))
    (hl : Tendsto low l (𝓝 0)) (hh : Tendsto high l (𝓝 0))
    (K : ℝ) (lo : ∀ i, benchmark i - low i ≤ loss i)
    (hi : ∀ i, loss i ≤ benchmark i + K * √(√(δ i)) + high i) :
    Tendsto (fun i => loss i - benchmark i) l (𝓝 0) := by
  have ha : Tendsto (fun i => -(low i)) l (𝓝 0) := by simpa using hl.neg
  have hb : Tendsto (fun i => K * √(√(δ i)) + high i) l (𝓝 0) := by
    simpa using (hd.sqrt.sqrt.const_mul K).add hh
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le ha hb
    (fun i => by linarith only [lo i]) (fun i => by linarith only [hi i])

/-- A quantitative bad-event estimate. If E[X^2] <= K, and the indicator
B has expectation at most η², its contribution is at most (1+K)η/2.
The same inequality is valid for the nonnegative envelope used here. -/
theorem tail_estimate (X B : Ω → ℝ) (hB : ∀ w, B w = 0 ∨ B w = 1)
    {K η : ℝ} (hp : 0 < η)
    (iB : Integrable B μ) (iX : Integrable (fun w => X w^2) μ)
    (iT : Integrable (fun w => X w * B w) μ)
    (hsmall : (∫ w, B w ∂μ) ≤ η^2)
    (hsecond : (∫ w, X w^2 ∂μ) ≤ K) :
    (∫ w, X w * B w ∂μ) ≤ (1+K)*η/2 := by
  have point : (fun w => 2*η*(X w * B w)) ≤ (fun w => η^2*X w^2 + B w) := by
    intro w
    rcases hB w with hb|hb
    · simp [hb]; positivity
    · simp only [hb]
      nlinarith only [sq_nonneg (η*X w-1)]
  have hm := integral_mono (iT.const_mul (2*η)) ((iX.const_mul (η^2)).add iB) point
  simp only [Pi.add_apply] at hm
  rw [integral_const_mul,integral_add (iX.const_mul (η^2)) iB,integral_const_mul] at hm
  apply le_of_mul_le_mul_left _ hp
  linarith only [hm,hsmall,mul_le_mul_of_nonneg_left hsecond (sq_nonneg η)]

/-- Exact common-frame dual formula in normalized singular coordinates.
Choosing each diagonal sign attains the transport cost. -/
theorem aligned_dual (I : Type*) [Fintype I] (x y : I → ℝ) :
    IsGreatest {v : ℝ | ∃ c : I → ℝ, (∀ i, |c i| ≤ 1) ∧
      v = ∑ i, (x i-y i)*c i} (∑ i, |x i-y i|) := by
  constructor
  · refine ⟨fun i => if x i-y i < 0 then -1 else 1,?_,?_⟩
    · intro i; dsimp only; split <;> norm_num
    · apply Finset.sum_congr rfl
      intro i _
      dsimp only
      split
      · rename_i h; rw [abs_of_neg h]; ring
      · rename_i h; rw [abs_of_nonneg (le_of_not_gt h)]; ring
  · rintro v ⟨c,hc,rfl⟩
    apply Finset.sum_le_sum
    intro i _
    apply (le_abs_self _).trans
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hc i)

end
end Polar

#print axioms Polar.quantile_transfer
#print axioms Polar.good_event_transfer
#print axioms Polar.worst_case_transfer
#print axioms Polar.transfer_limit
#print axioms Polar.tail_estimate
#print axioms Polar.aligned_dual
