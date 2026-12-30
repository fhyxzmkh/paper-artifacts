import Sequence
import GaussianGain
import NormalBound
set_option autoImplicit false
set_option maxHeartbeats 1200000
noncomputable section
open Paper Filter Topology
namespace Sprint

def bench (p : Budget) :=
  normalMinimax (gaussianMomentValue p.eps 1 / Real.sqrt 100) / 4

theorem bench_lower (p : Budget) : (1-70/10000*p.a^2)/4 < bench p := by
  have g := M_upper p
  have t := pow_le_pow_left₀ g.1 g.2 2
  have h := normal_lower (gaussianMomentValue p.eps 1 / Real.sqrt 100)
  rw [div_pow,Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 100)] at h
  unfold bench
  nlinarith only [h,t,sq_pos_of_pos p.pos]

theorem witness_ok (p : Budget) (m : ℕ) :
    PureLDP (witness p m) p.eps ∧
    Calibrated (witness p m) (fun _ => p.a/(50*dim m)) ∧
    (∀ z, 1/50 ≤ uniformOutputDensity (witness p m) z) ∧
    (∀ j k, (∑ y, uniformAverage (witness p m) y * (sign (y j)*sign (y k))) =
      if j=k then 1 else 0) ∧
    (49/50:ℝ)^2 * 2^(dim m) / (4*dim m) ≤ densityL2 (witness p m) ^ 2 ∧
    (49/50:ℝ)^2 * (dim m:ℝ)^3 / 2 ≤ fourth (witness p m) ∧
    fourth (witness p m) ≤ (dim m:ℝ)^3 :=
  ⟨privacy (frame m) p (dim_pos m),calibrated (frame m) p (dim_pos m),floorBound (frame m) p (dim_pos m),isotropic (frame m) p (dim_pos m),densityLower (frame m) p (dim_pos m),
    fourthLower (frame m) p (dim_pos m),fourthUpper (frame m) p (dim_pos m)⟩

theorem upper_limit (p : Budget) :
    limsup (fun m => (jointRisk (users m) (witness p m) : EReal)) atTop ≤
      (((1-79/10000*p.a^2)/4 : ℝ) : EReal) := by
  refine limsup_le_of_le (h := ?_)
  filter_upwards [eventually_upper p] with m hm
  exact EReal.coe_le_coe_iff.mpr hm

theorem regular_lower (p : Budget) {γ C : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hc : 1 ≤ C)
    (Q : ∀ m, Channel (dim m)) (hq : ∀ m, DecoderMode.joint.admissible (Q m) p.eps γ C) :
    (bench p : EReal) ≤ liminf (fun m => (jointRisk (users m) (Q m) : EReal)) atTop := by
  have h := (sharpOrder_rate p.eps γ C (eps_pos p) hg hg' hc).2.2 1 le_rfl users dim
    (fun m => ⟨users_pos m,dim_pos m⟩) users_top dim_top
    (.boundedInformation 100 (by norm_num)) ratio .joint
  exact h.1 Q hq (Or.inl rfl)

theorem separation (p : Budget) {γ C : ℝ} (hg : 0 < γ) (hg' : γ ≤ 1) (hc : 1 ≤ C)
    (Q : ∀ m, Channel (dim m)) (hq : ∀ m, DecoderMode.joint.admissible (Q m) p.eps γ C) :
    limsup (fun m => (jointRisk (users m) (witness p m) : EReal)) atTop <
    liminf (fun m => (jointRisk (users m) (Q m) : EReal)) atTop := by
  refine lt_of_le_of_lt (upper_limit p) (lt_of_lt_of_le ?_ (regular_lower p hg hg' hc Q hq))
  rw [EReal.coe_lt_coe_iff]
  exact lt_trans (by nlinarith only [sq_pos_of_pos p.pos]) (bench_lower p)

#print axioms witness_ok
#print axioms bench_lower
#print axioms upper_limit
#print axioms regular_lower
#print axioms separation
end Sprint
