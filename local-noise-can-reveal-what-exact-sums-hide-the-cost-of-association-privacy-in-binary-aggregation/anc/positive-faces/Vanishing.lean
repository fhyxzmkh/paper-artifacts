import FacesOnly
set_option autoImplicit false
set_option maxHeartbeats 300000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

open Asymptotics

/-- Optimizing the smoothing variance in the finite inequality. -/
theorem explicit_bound (he : 0 < ε) (hp : PureLDP Q ε) (hc : Calibrated Q μ)
    (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (ht : 0 < T) :
    let M := gaussianMomentValue ε 1
    (1-1/K)*((∑ i, q Q K μ i)/(T:ℝ)) ≤
      M + 2*Real.sqrt (M * (Real.exp ε-1) * mesh T γ K) := by
  intro m
  have hm : 0 < m := (gaussianMomentValue_positive_attained he (by decide : 0 < 1)).1
  have hK : 0 < K := by linarith
  have hd : 0 < mesh T γ K := by unfold mesh;positivity
  have hr := sub_pos.mpr (Real.one_lt_exp_iff.mpr he)
  let b := Real.sqrt (m*(Real.exp ε-1)*mesh T γ K)
  have hb : 0 < b := by unfold b;positivity
  have hb2 : b^2 = m*(Real.exp ε-1)*mesh T γ K := Real.sq_sqrt (by positivity)
  have hu : 0 < 2*b/m := by positivity
  refine (normalized_finite he hp hc hf hg hk ht (Real.sqrt_pos.mpr hu)).trans_eq ?_
  rw [Real.sq_sqrt hu.le]
  change (1+2*b/m/2)*m + (Real.exp ε-1)*(2*mesh T γ K/(2*b/m)) = m+2*b
  have he1 : 2*b/m/2*m=b := by field_simp
  have he2 : (Real.exp ε-1)*(2*mesh T γ K/(2*b/m))=b := by
    rw [← mul_div_assoc,div_eq_iff (by positivity),← mul_div_assoc,eq_div_iff hm.ne']
    linear_combination -2*hb2
  rw [he2,add_mul,he1,one_mul]
  ring

section
variable {t N : ℕ → ℕ} {k : ℕ}

theorem vanishing {d f : ℕ → ℝ} (hn : Tendsto N atTop atTop)
    (hd : StaticOrderTarget 2 N d) (hf : FeedbackOrderTarget 2 N f) :
    Tendsto d atTop (𝓝 0) ∧ Tendsto f atTop (𝓝 0) := by
  constructor
  · rcases hd with h|h
    · omega
    apply h.2.tendsto_zero_of_tendsto (y:=1)
    have e : 1-((↑(2:ℕ)):ℝ)/2 = 0 := by norm_num
    simp only [e, Real.rpow_zero]
    exact tendsto_const_nhds
  · apply (hf le_rfl).trans_tendsto
    have h : Tendsto (fun j => (N j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
    have e : (1-((↑(2:ℕ)):ℝ))/2 = -(1/2:ℝ) := by norm_num
    simp only [e]
    exact (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 1/2)).comp h

theorem attain (he : 0 < ε) (hk : k = 1 ∨ k = 2) (hpos : ∀ j, 0 < N j ∧ 0 < t j)
    (hn : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0)) :
    ∃ q : ∀ j, MaskLaw (t j),
      (∀ j, PureLDP (q j).channel ε ∧ (∃ m, Calibrated (q j).channel m) ∧
        Faces (q j).channel 1) ∧
      Tendsto (fun j => D (q j).channel (N j)) atTop (𝓝 0) ∧
      Tendsto (fun j => Dfb (q j) (N j)) atTop (𝓝 0) ∧
      Tendsto (fun j => (N j:ℝ)/t j * jointRisk (N j) (q j).channel)
        atTop (𝓝 (1/(4*(gaussianMomentValue ε k)^2))) := by
  obtain ⟨q,hq,hd,hf,hL⟩ := upper he hk hpos hn ht hr
  obtain ⟨h1,h2⟩ := vanishing hn hd hf
  exact ⟨q,hq,h1,h2,hL⟩

end
#print axioms explicit_bound
#print axioms attain
end FaceSharp
end
