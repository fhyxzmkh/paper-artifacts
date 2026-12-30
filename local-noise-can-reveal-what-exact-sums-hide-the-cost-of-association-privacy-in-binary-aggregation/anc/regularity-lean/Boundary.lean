import General
import Faces
import FourthControl

set_option autoImplicit false
set_option maxHeartbeats 900000
noncomputable section
open Paper Filter Topology
namespace Sprint

theorem old_implies_faces_and_fourth {T : ℕ} {Q : Channel T} {γ C : ℝ} (hg : 0 ≤ γ)
    (h : Regular Q γ C) :
    Faces Q γ ∧ fourth Q ≤ 3*C^2*(T:ℝ)^2 := by
  refine ⟨floor_implies_faces hg h.1,(regular_fourth Q).trans ?_⟩
  have nn : 0 ≤ densityL2 Q := Real.sqrt_nonneg _
  exact (mul_le_mul (sub_le_self _ (by positivity)) (pow_le_pow_left₀ nn h.2 2)
    (sq_nonneg _) (by positivity)).trans_eq (by ring)

/-- At order one only. The comparison class has a fixed L² bound. -/
theorem boundary (p : Budget) :
    (∀ m, PureLDP (witness p m) p.eps ∧
      Calibrated (witness p m) (fun _ => p.a/(50*dim m)) ∧
      (∀ z, 1/50 ≤ uniformOutputDensity (witness p m) z) ∧
      Faces (witness p m) (1/50) ∧
      (∀ j k, (∑ y, uniformAverage (witness p m) y * (sign (y j)*sign (y k))) =
        if j=k then 1 else 0) ∧
      (49/50:ℝ)^2 * (dim m:ℝ)^3 / 2 ≤ fourth (witness p m) ∧
      fourth (witness p m) ≤ (dim m:ℝ)^3) ∧
    ∀ (n : ℕ → ℕ), (∀ m, 0 < n m) → Tendsto n atTop atTop →
      Tendsto (aspectRatio n dim) atTop (𝓝 100) →
      ∀ γ C : ℝ, 0 < γ → γ ≤ 1 → 1 ≤ C →
      ∀ (Q : ∀ m, Channel (dim m)), (∀ m, DecoderMode.joint.admissible (Q m) p.eps γ C) →
      limsup (fun m => (jointRisk (n m) (witness p m) : EReal)) atTop <
      liminf (fun m => (jointRisk (n m) (Q m) : EReal)) atTop := by
  constructor
  · intro m
    obtain ⟨prv,cal,floor,iso,_,lo,hi⟩ := witness_ok p m
    exact ⟨prv,cal,floor,floor_implies_faces (by norm_num) floor,iso,lo,hi⟩
  · intro n hn hn' hr γ C hg hg' hc Q hq
    exact all_sizes p n hn hn' hr hg hg' hc Q hq

#print axioms old_implies_faces_and_fourth
#print axioms boundary
end Sprint
