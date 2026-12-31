import V8Math.GainBias
import V8Math.ThreeWidth

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem gain_cut_exists {a : ℝ} (ha : 0 < a) (hb : a < 1) :
    ∃ x : ℝ, 0 ≤ x ∧ oddGaussianTail x = a := by
  have hc : Continuous oddGaussianTail :=
    continuous_iff_continuousAt.mpr fun x => (dOddGaussianTail x).continuousAt
  obtain ⟨y,hy,hz⟩ := ((eventually_ge_atTop (0:ℝ)).and
    (oddGaussianTail_limit.eventually (lt_mem_nhds hb))).exists
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hy hc.continuousOn
    (show a ∈ Icc (oddGaussianTail 0) (oddGaussianTail y) from
      ⟨by rw [oddGaussianTail_zero];exact ha.le,le_of_lt hz⟩)
  exact ⟨x,hx.1,he⟩

theorem gain_cuts : ∃ l r : ℝ, 0 ≤ l ∧ l < r ∧
    ∀ v, signVariance < splitGain v ↔ l < |v| ∧ |v| < r := by
  have hb : capBiasUnit < 1 := by nlinarith [biasUnit_bounds.2.1]
  have hp := biasUnit_pos
  obtain ⟨l,hl,he⟩ := gain_cut_exists (a := (1-capBiasUnit)/2) (by linarith) (by linarith)
  obtain ⟨r,_,hf⟩ := gain_cut_exists (a := (1+capBiasUnit)/2) (by linarith) (by linarith)
  refine ⟨l,r,hl,oddGaussianTail_strictMono.lt_iff_lt.mp (by linarith),fun v => ?_⟩
  have hv : |oddGaussianTail v| = oddGaussianTail |v| := by
    rcases le_total 0 v with h|h
    · rw [abs_of_nonneg h,abs_of_nonneg (oddGaussianTail_nonneg h)]
    · rw [abs_of_nonpos h,oddGaussianTail_odd,abs_of_nonpos
        ((oddGaussianTail_strictMono.monotone h).trans_eq oddGaussianTail_zero)]
  rw [splitGain_event,abs_lt,pairQ,hv,← oddGaussianTail_strictMono.lt_iff_lt (a := l),
    ← oddGaussianTail_strictMono.lt_iff_lt (a := |v|),he,hf]
  constructor <;> intro h <;> constructor <;> linarith [h.1,h.2]

theorem oddGaussianTail_change (x y : ℝ) :
    |oddGaussianTail x-oddGaussianTail y| ≤ capBiasUnit*|x-y| := by
  have hb : 2*stdPeak = capBiasUnit := by
    simpa [phi_eq,stdPeak] using capBiasUnit_density
  have h (u v : ℝ) (hu : u ≤ v) :
      oddGaussianTail v-oddGaussianTail u ≤ capBiasUnit*(v-u) := by
    rw [oddGaussianTail,oddGaussianTail,← hb]
    linarith only [Q_drop hu,Q_drop (neg_le_neg hu)]
  rcases le_total x y with h₁|h₁
  · rw [abs_sub_comm,abs_sub_comm x y,abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr (oddGaussianTail_strictMono.monotone h₁))]
    exact h x y h₁
  · rw [abs_of_nonneg (sub_nonneg.mpr h₁),
      abs_of_nonneg (sub_nonneg.mpr (oddGaussianTail_strictMono.monotone h₁))]
    exact h y x h₁

end
end V8.RealModel
