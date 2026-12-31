import V8Math.SamplingKL
import V8Math.HarmonicOverlap
import V8Math.IndividualBatch

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {N : ℕ} {ε : ℝ}

def samplingRadius (N : ℕ) := 1/(2*√(N:ℝ))

theorem sampling_radius (hn : 1 ≤ N) :
    samplingRadius N ∈ Icc (-1:ℝ) 1 ∧ samplingRadius N ^ 2 = 1/(4*N) := by
  have hh : 1 ≤ √(N:ℝ) := one_le_sqrt.mpr (by exact_mod_cast hn)
  unfold samplingRadius
  refine ⟨⟨by linarith [show (0:ℝ) ≤ 1/(2*√(N:ℝ)) by positivity],
    (div_le_iff₀ (by linarith)).mpr (by linarith)⟩,?_⟩
  rw [div_pow,mul_pow,sq_sqrt (by positivity)]
  norm_num

theorem sampling_separation (hn : 1 ≤ N) :
    let u := samplingRadius N
    klDiv (normalSample N u) (normalSample N (-u)) = ENNReal.ofReal (1/2) ∧
    CommonMass (normalSample N u) (normalSample N (-u)) (1/2) := by
  intro u
  have hp : (0:ℝ) < N := by exact_mod_cast hn
  have hu : u^2 = 1/(4*N) := (sampling_radius hn).2
  have hv : N*u^2/2 = 1/8 := by rw [hu];field_simp;norm_num
  constructor
  · rw [normalSample_KL_shift,show -u-u = -2*u by ring,mul_pow]
    exact congrArg ENNReal.ofReal (by linarith)
  have hc (a : ℝ) : normalSample N a ≪ normalSample N 0 := by
    rw [normalSample_density N a]
    exact withDensity_absolutelyContinuous _ _
  have h (a : ℝ) : klDiv (normalSample N 0) (normalSample N a) ≠ ⊤ := by
    rw [normalSample_KL]
    exact ENNReal.ofReal_ne_top
  have hm := reverse_overlap (hc u) (hc (-u)) (h u) (h (-u))
  rw [normalSample_KL,normalSample_KL,neg_sq,hv,ENNReal.toReal_ofReal (by norm_num),
    show √((1:ℝ)/8+1/8) = 1/2 by
      rw [show (1:ℝ)/8+1/8 = (1/2)^2 by norm_num,Real.sqrt_sq (by norm_num)]] at hm
  exact hm.relax (by norm_num)

theorem sampling_tv (hn : 1 ≤ N) :
    tvDist (normalSample N (samplingRadius N)) (normalSample N (-samplingRadius N))/2 ≤ 1/2 :=
  (sampling_separation hn).2.variation.trans_eq (by norm_num)

theorem sampling_lower (hn : 1 ≤ N) (he : 0 ≤ ε) :
    1/(8*N:ℝ) ≤ individualMinimax N ε := by
  have h := record_pair_lower (R := fun P => copies P N)
    (S := fun μ P => InBand μ ε P) (fun _ _ hp => by let _ := hp.1;infer_instance)
    (sampling_radius hn).1 (gaussian_in_band _ he) (gaussian_in_band _ he)
    (sampling_separation hn).2
  rw [(sampling_radius hn).2] at h
  exact le_trans (le_of_eq (by ring)) h

end
end V8.RealModel
