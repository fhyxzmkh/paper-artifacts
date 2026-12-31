import V8Math.ScreenSelectionDerivative
import V8Math.ScreenPairRankRisk

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace V8.RealModel.ScreenGrid
noncomputable section

open Ranks

theorem singleCut_pairRankRisk {n : ℕ} (r : Fin (n+1)) {ρ b C : ℝ}
    (hρ : 0 ≤ ρ) (hb : b ∈ Ico (0:ℝ) 1) {f g lower upper : ℝ → ℝ}
    (hf : Antitone f) (mg : Measurable g) (hL : Antitone lower) (hU : Antitone upper)
    (hf₀ : ∀ x, f x ∈ Icc 0 C) (hg₀ : ∀ x, g x ∈ Icc 0 C)
    (hL₀ : ∀ x, lower x ∈ Icc 0 C) (hU₀ : ∀ x, upper x ∈ Icc 0 C)
    (hLf : ∀ x, lower x ≤ f x) (hfU : ∀ x, f x ≤ upper x)
    (hSame : ∀ x, b < x → lower x = f x) :
    ∃ t ∈ Icc 0 b, pairRankRisk (n+2) (r.val+1) ρ f g ≤
      pairRankRisk (n+2) (r.val+1) ρ (cutProfile t lower upper) g := by
  let N := n+2
  let P := uniformSample N
  let k := r.val+1
  let F : Reports N → ℝ := Ranks.average k f
  let G : Reports N → ℝ := Ranks.average k g
  let m := ∫ u, F u ∂P
  let mG := ∫ u, G u ∂P
  let weight (x : ℝ) := (1+ρ)*selectedAverageMean r C f x-(mG+ρ*m)
  have hA : 0 ≤ 1+ρ := by linarith only [hρ]
  have hW : AntitoneOn weight (Icc 0 b) := by
    intro x hx y hy hxy
    exact sub_le_sub_right (mul_le_mul_of_nonneg_left
      (selectedAverageMean_antitoneOn r hf hf₀ ⟨hx.1,hx.2.trans_lt hb.2⟩
        ⟨hy.1,hy.2.trans_lt hb.2⟩ hxy) hA) _
  obtain ⟨t,ht,hSign⟩ := cutProfile_improves_weight hb.1 hW
    (fun x _ => hLf x) (fun x _ => hfU x)
  let f' := cutProfile t lower upper
  let F' : Reports N → ℝ := Ranks.average k f'
  let q (x : ℝ) := f' x-f x
  have hf' : Antitone f' :=
    fun x y hxy => cutProfile_antitoneOn (hL.antitoneOn univ) (hU.antitoneOn univ)
      (fun x (_ : x ∈ univ) => (hLf x).trans (hfU x)) t (mem_univ _) (mem_univ _) hxy
  have hf₁ (x : ℝ) : f' x ∈ Icc 0 C := by
    unfold f' cutProfile
    split_ifs
    · exact hU₀ x
    · exact hL₀ x
  have hC' : 0 ≤ C := (hf₀ 0).1.trans (hf₀ 0).2
  have hq (x : ℝ) : |q x| ≤ 2*C :=
    (abs_sub_le _ 0 _).trans (by
      simp only [sub_zero,zero_sub,abs_neg,abs_of_nonneg (hf₁ x).1,abs_of_nonneg (hf₀ x).1]
      linarith only [(hf₁ x).2,(hf₀ x).2])
  have hfm (x : ℝ) : |f x| ≤ C := (abs_of_nonneg (hf₀ x).1).trans_le (hf₀ x).2
  have hk : 0 < k := by unfold k; omega
  have hkn : k ≤ N := by dsimp [k,N]; omega
  have hF : MemLp F 2 P := rankAverage_memLp hk hkn hf.measurable hf₀
  have hF' : MemLp F' 2 P := rankAverage_memLp hk hkn hf'.measurable hf₁
  have hG : MemLp G 2 P := rankAverage_memLp hk hkn mg hg₀
  have hI : 0 ≤ ∫ u, ((1+ρ)*F u-(mG+ρ*m))*(F' u-F u) ∂P := by
    have he (u : Reports N) : F' u-F u = Ranks.average k q u := (average_sub k f' f u).symm
    simp_rw [he]
    have mq : Measurable q := hf'.measurable.sub hf.measurable
    have hDeriv : (∫ u, ((1+ρ)*F u-(mG+ρ*m))*Ranks.average k q u ∂P) =
        ((n+2:ℝ)/((r.val+1:ℕ):ℝ))*
          (∫ x, q x*selectedScore r (1+ρ) (mG+ρ*m) f x ∂uniformCoin) :=
      selection_derivative_integral r (1+ρ) (mG+ρ*m) hf.measurable mq hfm hq
    rw [hDeriv]
    apply mul_nonneg (by positivity)
    apply integral_nonneg_of_ae
    have htne : ∀ᵐ x ∂uniformCoin, x ≠ t := by
      rw [ae_iff]
      simp [uniformCoin]
    filter_upwards [coin_interior,htne] with x hx ht'
    by_cases hxb : x ≤ b
    · rw [selectedScore_eq r (1+ρ) (mG+ρ*m) hf.measurable hf₀ ⟨hx.1.le,hx.2⟩]
      change 0 ≤ q x*((selectionLaw r).real (Ici x)*weight x)
      rw [show q x*((selectionLaw r).real (Ici x)*weight x) =
        (selectionLaw r).real (Ici x)*(weight x*q x) by ring]
      exact mul_nonneg measureReal_nonneg (hSign x ⟨hx.1.le,hxb⟩ ht')
    · have hh : ¬x < t := fun h => hxb (h.le.trans ht.2)
      have he : q x = 0 := by
        change cutProfile t lower upper x-f x = 0
        rw [cutProfile,ite_eq_right hh,hSame x (lt_of_not_ge hxb),sub_self]
      rw [he,zero_mul]
      exact le_rfl
  let D : Reports N → ℝ := fun u => F' u-F u
  let d := ∫ u, D u ∂P
  let s := ∫ u, (D u)^2 ∂P
  let c := ∫ u, F u*D u ∂P
  let v := ∫ u, (F u)^2 ∂P
  let w := ∫ u, (G u)^2 ∂P
  have hD : MemLp D 2 P := hF'.sub hF
  have id' : Integrable D P := hD.integrable one_le_two
  have iP : Integrable (fun u => F u*D u) P := hF.integrable_mul hD
  have iF : Integrable (fun u => F u^2) P := (memLp_two_iff_integrable_sq hF.aestronglyMeasurable).1 hF
  have iD : Integrable (fun u => D u^2) P := (memLp_two_iff_integrable_sq hD.aestronglyMeasurable).1 hD
  have hj : d^2 ≤ s := by
    have e := variance_eq_sub hD
    change variance D P = s-d^2 at e
    exact sub_nonneg.mp (e ▸ variance_nonneg D P)
  have hD₁ : m+d = ∫ u, F' u ∂P := by
    change (∫ u, F u ∂P)+(∫ u, D u ∂P)=_
    have he : (∫ u, F u+D u ∂P) = (∫ u, F u ∂P)+(∫ u, D u ∂P) :=
      integral_add (hF.integrable one_le_two) id'
    rw [← he]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by unfold D; ring
  have hD₂ : v+2*c+s = ∫ u, F' u^2 ∂P := by
    change (∫ u, F u^2 ∂P)+2*(∫ u, F u*D u ∂P)+(∫ u, D u^2 ∂P)=_
    let J (u : Reports N) := F u^2+2*(F u*D u)
    have hJ : Integrable J P := iF.add (iP.const_mul 2)
    have e₂ : (∫ u, 2*(F u*D u) ∂P) = 2*(∫ u, F u*D u ∂P) := integral_const_mul _ _
    have e₃ : (∫ u, J u ∂P) = (∫ u, F u^2 ∂P)+(∫ u, 2*(F u*D u) ∂P) :=
      integral_add iF (iP.const_mul 2)
    have e₄ : (∫ u, J u+D u^2 ∂P) = (∫ u, J u ∂P)+(∫ u, D u^2 ∂P) := integral_add hJ iD
    rw [← e₂,← e₃,← e₄]
    apply integral_congr_ae
    exact ae_of_all _ fun u => by unfold D; ring
  have hD₃ : 0 ≤ (1+ρ)*c-(mG+ρ*m)*d := by
    change 0 ≤ ∫ u, ((1+ρ)*F u-(mG+ρ*m))*D u ∂P at hI
    simp_rw [sub_mul,mul_assoc] at hI
    let J (u : Reports N) := (1+ρ)*(F u*D u)
    let K (u : Reports N) := (mG+ρ*m)*D u
    have ee : (∫ u, J u-K u ∂P) = (∫ u, J u ∂P)-(∫ u, K u ∂P) :=
      integral_sub (iP.const_mul _) (id'.const_mul _)
    change 0 ≤ ∫ u, J u-K u ∂P at hI
    rw [ee] at hI
    simp only [J,K,integral_const_mul] at hI
    exact hI
  have h := pairRiskFormula_cut_linearization
    (ρ := ρ) (m := m) (b := mG) (v := v) (w := w) (d := d) (s := s) (c := c) hρ hj
  rw [hD₁,hD₂] at h
  refine ⟨t,ht,?_⟩
  change pairRiskFormula ρ m mG v w ≤ pairRiskFormula ρ (∫ u, F' u ∂P) mG (∫ u, F' u^2 ∂P) w
  linarith only [h,hD₃]

end
end V8.RealModel.ScreenGrid
