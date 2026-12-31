import V8Math.RankCovariancePaper
import V8Math.OppositeRisk

open Real MeasureTheory ProbabilityTheory
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel.Ranks
noncomputable section

theorem squared_loss_of_covariance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {F G : Ω → ℝ} (hF : MemLp F 2 P) (hG : MemLp G 2 P)
    {ρ : ℝ} (hρ : 0 ≤ ρ)
    (hc : |covariance F G P| ≤ ρ * sqrt (variance F P) * sqrt (variance G P)) :
    (∫ z, (F z-G z)^2 ∂P) ≤
      ((∫ z, F z ∂P)-(∫ z, G z ∂P))^2+(1+ρ)*(variance F P+variance G P) := by
  have h := variance_eq_sub (hF.sub hG)
  rw [variance_sub hF hG] at h
  simp only [Pi.pow_apply,Pi.sub_apply] at h
  rw [integral_sub (hF.integrable one_le_two) (hG.integrable one_le_two)] at h
  have hS : 2*sqrt (variance F P)*sqrt (variance G P) ≤ variance F P+variance G P := by
    nlinarith only [sq_nonneg (sqrt (variance F P)-sqrt (variance G P)),
      sq_sqrt (variance_nonneg F P),sq_sqrt (variance_nonneg G P)]
  have hC : -covariance F G P ≤ _ := (neg_le_abs _).trans hc
  have hT := mul_le_mul_of_nonneg_left hS hρ
  nlinarith only [h,hC,hT]

theorem opposite_rank_risk_of_uniform_pairs {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n+2)
    (κ : Fin (n+2) → Measure (ℝ × ℝ)) [∀ i, IsProbabilityMeasure (κ i)]
    (hX : ∀ i, MeasurePreserving Prod.fst (κ i) uniformCoin)
    (hY : ∀ i, MeasurePreserving Prod.snd (κ i) uniformCoin)
    {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g)
    {C : ℝ} (hfb : ∀ u, f u ∈ Set.Icc 0 C) (hgb : ∀ u, g u ∈ Set.Icc 0 C) :
    let P := uniformSample (n+2)
    let ρ := (k:ℝ)/((n:ℝ)+3-k)
    let F : Reports (n+2) → ℝ := average k f
    let G : Reports (n+2) → ℝ := average k g
    (∫ z, ((F (firstOf z)-G (secondOf z))/2)^2 ∂Measure.pi κ) ≤
      (((∫ z, F z ∂P)-(∫ z, G z ∂P))^2+(1+ρ)*(variance F P+variance G P))/4 := by
  let P := uniformSample (n+2)
  let ρ := (k:ℝ)/((n:ℝ)+3-k)
  let F : Reports (n+2) → ℝ := average k f
  let G : Reports (n+2) → ℝ := average k g
  let GM := G ∘ mirror
  have mF := average_meas (n+2) k hf.measurable
  have mG := average_meas (n+2) k hg.measurable
  have hC0 := (hfb 0).1.trans (hfb 0).2
  have h₁ (x : ℝ) : |f x| ≤ C := abs_le.mpr ⟨(neg_nonpos.mpr hC0).trans (hfb x).1,(hfb x).2⟩
  have h₂ (x : ℝ) : |g x| ≤ C := abs_le.mpr ⟨(neg_nonpos.mpr hC0).trans (hgb x).1,(hgb x).2⟩
  have hCov := opposite_rank_covariance_k hk hn hf.measurable hg.measurable h₁ h₂
  have hI : IdentDistrib mirror id P P := ⟨(mirror_law (n+2)).measurable.aemeasurable,
    measurable_id.aemeasurable,by rw [(mirror_law (n+2)).map_eq,Measure.map_id]⟩
  have hD : IdentDistrib GM G P P := hI.comp mG
  have hB (h : ℝ → ℝ) (hC : ∀ x, |h x| ≤ C) (u : Reports (n+2)) :
      |average k h u| ≤ ((n+2:ℝ)*C)/k := by
    rw [average,abs_div,abs_of_nonneg (show 0 ≤ (k:ℝ) from Nat.cast_nonneg k)]
    apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg k)
    unfold total
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin (n+2), C := Finset.sum_le_sum fun i _ => by
        by_cases hi : i.val < k
        · simpa only [entry,ite_eq_left hi,one_mul] using hC (order i u)
        · simp only [entry,ite_eq_right hi,zero_mul,abs_zero]
          exact (abs_nonneg _).trans (hC 0)
      _ = _ := by simp
  have hF : MemLp F 2 P := MemLp.of_bound mF.aestronglyMeasurable _ (ae_of_all _ fun u => by
    rw [Real.norm_eq_abs]; exact hB f h₁ u)
  have hG : MemLp GM 2 P := MemLp.of_bound (mG.comp (mirror_law _).measurable).aestronglyMeasurable _
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hB g h₂ (mirror u))
  have hρ : 0 ≤ ρ := by
    unfold ρ
    have hn' : (2:ℝ)*k ≤ (n:ℝ)+2 := by exact_mod_cast hn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith only [hn',Nat.cast_nonneg (α := ℝ) n])
  have hmax := opposite_rank_loss_max (k := k) κ hX hY hf hg hfb hgb
  have hsub := squared_loss_of_covariance hF hG hρ hCov
  rw [hD.integral_eq,hD.variance_eq] at hsub
  change (∫ z, ((F (firstOf z)-G (secondOf z))/2)^2 ∂Measure.pi κ) ≤ _
  simp_rw [div_pow,show (2:ℝ)^2 = 4 by norm_num,integral_div]
  exact div_le_div_of_nonneg_right (hmax.trans hsub) (by norm_num)

end
end V8.RealModel.Ranks
