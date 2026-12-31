import V8Math.GainCounts

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

variable {ι : Type*} {F : Filter ι} {N m : ι → ℕ} {ε : ι → ℝ} {lam : ℝ}

theorem gainN_limit (hs : ∀ᶠ i in F, 3 ≤ m i)
    (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) :
    Tendsto (fun i => gainN (N i) (m i)*ε i^2) F atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [hs,hn.eventually (eventually_ge_atTop (b+2*(lam+1))),
    hm.eventually (gt_mem_nhds (show lam < lam+1 by linarith))] with i hi h₁ h₂
  have h : N i ≤ gainN (N i) (m i)+2*m i := by
    have := (gain_counts hi).2.2.2.2
    unfold gainN;omega
  have hc : (N i:ℝ) ≤ gainN (N i) (m i)+2*(m i:ℝ) := by exact_mod_cast h
  change m i*ε i^2 < lam+1 at h₂
  linarith only [h₁,h₂,mul_le_mul_of_nonneg_right hc (sq_nonneg (ε i))]

theorem gain_ready (hs : ∀ᶠ i in F, 3 ≤ m i) (hp : ∀ᶠ i in F, 0 < ε i)
    (he : Tendsto ε F (𝓝 0)) (hn : Tendsto (fun i => N i*ε i^2) F atTop)
    (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) :
    ∀ᶠ i in F, GainRegime (gainN (N i) (m i)) (ε i) ∧
      N i = gainN (N i) (m i)+3*gainK (m i)+gainJ (m i) ∧
      BudgetDomain (N i) (m i) (ε i) := by
  filter_upwards [hs,hp,he.eventually (gt_mem_nhds (by norm_num : (0:ℝ)<0.0001)),
    (gainN_limit hs hn hm).eventually (eventually_ge_atTop 1000)] with i hi h₁ h₂ h₃
  have hu : ε i < 0.0001 := h₂
  have hr : GainRegime (gainN (N i) (m i)) (ε i) := ⟨h₁,hu.le,h₃⟩
  have h : 0 < gainN (N i) (m i) := by exact_mod_cast hr.npos
  have hx := (gain_counts hi).2.2.2.1
  unfold gainN at h
  refine ⟨hr,by unfold gainN;omega,by omega,by omega,h₁,by linarith⟩

theorem gain_sample_limit {n : ι → ℕ} (he : Tendsto ε F (𝓝 0))
    (hn : Tendsto (fun i => n i*ε i^2) F atTop) :
    Tendsto (fun i => (1+ε i)/(n i*(capBiasUnit*ε i)^2)) F (𝓝 0) := by
  have ht := hn.atTop_mul_const (pow_pos biasUnit_pos 2)
  have hv : Tendsto (fun i => (n i:ℝ)*(capBiasUnit*ε i)^2) F atTop := by
    refine ht.congr (fun i => ?_)
    ring
  exact (he.const_add 1).div_atTop hv

end
end V8.RealModel
