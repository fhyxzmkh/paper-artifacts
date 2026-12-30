import FaceRate

set_option autoImplicit false
set_option maxHeartbeats 1450000
noncomputable section
open Paper Sprint Filter Topology
namespace CorePaper
variable {ε γ r : ℝ} {k : ℕ} {n T : ℕ → ℕ} {Q : ∀ i, Channel (T i)}

/-- The same mask gives both upper bounds at the requested tolerance, including zero. -/
theorem uniform_rates (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) :
    ∃ c C : ℝ, 0 < c ∧ c ≤ C ∧ ∃ N : ℕ, 8 ≤ N ∧
      ∀ n T : ℕ, N ≤ n → N ≤ T → ∀ δ : ℝ, 0 ≤ δ → δ ≤ 1 →
        c * rateTarget n T δ ≤ FaceRate.optimum n T ε γ δ ∧
        c * rateTarget n T δ ≤ optimalCoordinateRisk n T ε δ ∧
        ∃ q : MaskLaw T, FaceRate.valid q.channel n ε γ δ ∧ Dfb q n ≤ δ ∧
          FaceRate.optimum n T ε γ δ ≤ jointRisk n q.channel ∧
          optimalCoordinateRisk n T ε δ ≤ coordinateRisk n q.channel ∧
          jointRisk n q.channel ≤ coordinateRisk n q.channel ∧
          coordinateRisk n q.channel ≤ C * rateTarget n T δ := by
  obtain ⟨a,b,ha,hb,A,hA,hlo⟩ := FaceRate.sandwich he hg hg'
  obtain ⟨u,w,hu,hw,M,hM,hm⟩ := arbitraryTolerance_rate ε γ 1 he hg hg' le_rfl
  refine ⟨min a (min u w),w,lt_min ha (lt_min hu hw),
    (min_le_right _ _).trans (min_le_right _ _),max A M,by omega,?_⟩
  intro n T hn ht δ hd hd'
  have hT : 0 < T := by omega
  let _ : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  have hj := (momentOrder_bounds (by omega : 2 ≤ n) hT hd hd').1
  have hr : 0 ≤ rateTarget n T δ := le_min zero_le_one (by positivity)
  obtain ⟨hl,_⟩ := hlo n T (by omega) (by omega) δ hd hd'
  obtain ⟨_,_,hc,_,q,hp,hcal,hreg,hfb,_,hq⟩ := hm n T (by omega) (by omega) δ hd hd'
  have hv : FaceRate.valid q.channel n ε γ δ :=
    ⟨hp,hcal,(old_implies_faces_and_fourth hg.le hreg).1,(D_le_Dfb q n).trans hfb⟩
  refine ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) hr).trans hl,
    (mul_le_mul_of_nonneg_right ((min_le_right _ _).trans (min_le_left _ _)) hr).trans hc,
    q,hv,hfb,?_,?_,jointRisk_le_coordinateRisk _ _,hq⟩
  · apply csInf_le _ (show jointRisk n q.channel ∈ jointRisk n '' {Q | FaceRate.valid Q n ε γ δ}
      from ⟨_,hv,rfl⟩)
    exact ⟨0,by rintro _ ⟨Q,_,rfl⟩;exact jointRisk_nonneg _ Q⟩
  · apply csInf_le _ (show coordinateRisk n q.channel ∈ coordinateRisk n '' admissibleChannels n T ε δ
      from ⟨_,⟨hp,hcal,hv.2.2.2⟩,rfl⟩)
    exact ⟨0,by rintro _ ⟨Q,_,rfl⟩;exact coordinateRisk_nonneg _ Q⟩

end CorePaper
end
#print axioms CorePaper.uniform_rates
