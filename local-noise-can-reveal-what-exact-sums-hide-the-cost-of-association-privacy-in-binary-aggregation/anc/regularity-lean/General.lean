import Separation
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Paper Filter Topology
namespace Sprint

/-- The sample size need not be the explicit rounded example in Sequence. -/
theorem all_sizes (p : Budget) (n : ℕ → ℕ) (hn : ∀ m, 0 < n m)
    (hn' : Tendsto n atTop atTop) (hr : Tendsto (aspectRatio n dim) atTop (𝓝 100))
    {γ C : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hc : 1 ≤ C)
    (Q : ∀ m, Channel (dim m)) (hq : ∀ m, DecoderMode.joint.admissible (Q m) p.eps γ C) :
    limsup (fun m => (jointRisk (n m) (witness p m) : EReal)) atTop <
    liminf (fun m => (jointRisk (n m) (Q m) : EReal)) atTop := by
  have h : Tendsto (fun m => (n m:ℝ)/dim m) atTop (𝓝 (1/100)) := by
    simpa only [aspectRatio,inv_div,one_div,Function.comp_def] using
      hr.inv₀ (by norm_num : (100:ℝ) ≠ 0)
  have g : Tendsto (fun m => (dim m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp dim_top
  have hi : limsup (fun m => (jointRisk (n m) (witness p m) : EReal)) atTop ≤
      (((1-79/10000*p.a^2)/4 : ℝ) : EReal) := by
    refine limsup_le_of_le (h := ?_)
    filter_upwards [g.eventually (eventually_ge_atTop ((10:ℝ)^12)),
      h.eventually (Ici_mem_nhds (by norm_num : (999:ℝ)/100000 < 1/100)),
      h.eventually (Iic_mem_nhds (by norm_num : (1:ℝ)/100 < 1001/100000))] with m hm fl fh
    rw [EReal.coe_le_coe_iff,le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
    exact finite_risk (frame m) p (dim_pos m) hm (hn m) fl fh
  have lo : (bench p : EReal) ≤ liminf (fun m => (jointRisk (n m) (Q m) : EReal)) atTop := by
    have r := (sharpOrder_rate p.eps γ C (eps_pos p) hg hg' hc).2.2 1 le_rfl n dim
      (fun m => ⟨hn m,dim_pos m⟩) hn' dim_top (.boundedInformation 100 (by norm_num)) hr .joint
    exact r.1 Q hq (Or.inl rfl)
  refine lt_of_le_of_lt hi (lt_of_lt_of_le ?_ lo)
  rw [EReal.coe_lt_coe_iff]
  exact lt_trans (by nlinarith only [sq_pos_of_pos p.pos]) (bench_lower p)

#print axioms all_sizes
end Sprint
