import V8Math.ScreenMarkedOpposite
import V8Math.ScreenTrimRisk
import V8Math.ScreenMarkedGridRisk

open MeasureTheory ProbabilityTheory Set Real
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenGrid
noncomputable section

theorem opposite_pairRankRisk {n k : ℕ} (hk : 0 < k) (hn : 2*k ≤ n+2)
    {f g : ℝ → ℝ} (hf : Antitone f) (hg : Antitone g) (hfB : ∀ x, f x ∈ Icc 0 8)
    (hgB : ∀ x, g x ∈ Icc 0 8) :
    (∫ u : Reports (n+2), ((Ranks.average k f u-Ranks.average k g (Ranks.mirror u))/2)^2
      ∂uniformSample (n+2)) ≤ pairRankRisk (n+2) k ((k:ℝ)/(n+3-k)) f g := by
  let N := n+2
  let P := uniformSample N
  let F : Reports N → ℝ := Ranks.average k f
  let G : Reports N → ℝ := Ranks.average k g
  let J : Reports N → ℝ := G ∘ Ranks.mirror
  let ρ := (k:ℝ)/(n+3-k)
  have mF : Measurable F := Ranks.average_meas N k hf.measurable
  have mG : Measurable G := Ranks.average_meas N k hg.measurable
  have mJ : Measurable J := mG.comp (Ranks.mirror_law N).measurable
  have hF : MemLp F 2 P := MemLp.of_bound mF.aestronglyMeasurable 8 (ae_of_all _ fun u => by
    have h := rankAverage_mem (n:=N) (k:=k) (by norm_num) hfB u
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)
  have hG : MemLp G 2 P := MemLp.of_bound mG.aestronglyMeasurable 8 (ae_of_all _ fun u => by
    have h := rankAverage_mem (n:=N) (k:=k) (by norm_num) hgB u
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)
  have hJ : MemLp J 2 P := MemLp.of_bound mJ.aestronglyMeasurable 8 (ae_of_all _ fun u => by
    have h := rankAverage_mem (n:=N) (k:=k) (by norm_num) hgB (Ranks.mirror u)
    change ‖Ranks.average k g (Ranks.mirror u)‖ ≤ 8
    rw [Real.norm_eq_abs,abs_of_nonneg h.1]
    exact h.2)
  have hI : IdentDistrib (Ranks.mirror : Reports N → Reports N) id P P :=
    ⟨(Ranks.mirror_law N).measurable.aemeasurable,measurable_id.aemeasurable,
      by rw [(Ranks.mirror_law N).map_eq,Measure.map_id]⟩
  have hDJ : IdentDistrib J G P P := hI.comp mG
  have hρ : 0 ≤ ρ := by
    have hK : (2:ℝ)*k ≤ (n:ℝ)+2 := by exact_mod_cast hn
    exact div_nonneg (Nat.cast_nonneg _) (by linarith only [hK,Nat.cast_nonneg (α:=ℝ) n])
  have hf' (x : ℝ) : |f x| ≤ 8 := by rw [abs_of_nonneg (hfB x).1]; exact (hfB x).2
  have hg' (x : ℝ) : |g x| ≤ 8 := by rw [abs_of_nonneg (hgB x).1]; exact (hgB x).2
  have hc := Ranks.opposite_rank_covariance_k hk hn hf.measurable hg.measurable hf' hg'
  have h := Ranks.squared_loss_of_covariance hF hJ hρ hc
  rw [hDJ.integral_eq,hDJ.variance_eq] at h
  rw [pairRankRisk_eq_variances _ hF hG]
  simp_rw [div_pow,show (2:ℝ)^2=4 by norm_num,integral_div]
  exact div_le_div_of_nonneg_right h (by norm_num)

theorem marked_rank_trimmed_bound {n k r : ℕ} (hn : 100 ≤ n+2) (hk : 0 < k)
    (hk' : k ≤ 28) (hKN : 2*k ≤ n+2)
    (P : Measure ℝ) [IsProbabilityMeasure P] (α c : ℝ) :
    let N := n+2
    let θ := gridMaximum N
    let Q := markedRankInput P r α c 8
    let f := truncatedQuantile (markMarginal P (r-1) α c 8) 8 θ
    let g := truncatedQuantile (markMarginal (P.map (fun x => -x)) (r-1) α c 8) 8 θ
    (∫ z, ((Ranks.average k (Ranks.negClip 8) (Ranks.firstOf z)-
      Ranks.average k (Ranks.negClip 8) (Ranks.secondOf z))/2)^2 ∂Measure.pi (fun _ : Fin N => Q)) ≤
      pairRankRisk N k ((k:ℝ)/(n+3-k)) f g+32*exp (-36) := by
  let N := n+2
  let μ := markMarginal P (r-1) α c 8
  let ν := markMarginal (P.map (fun x => -x)) (r-1) α c 8
  let θ := gridMaximum N
  let f := truncatedQuantile μ 8 θ
  let g := truncatedQuantile ν 8 θ
  have hO := markedRank_opposite P N k r α c (B:=8) (by norm_num)
  have hO' := div_le_div_of_nonneg_right hO (show (0:ℝ) ≤ 4 by norm_num)
  simp_rw [← integral_div,← show (2:ℝ)^2=4 by norm_num,← div_pow] at hO'
  have hT := opposite_trimmed_risk hn hk' (μ:=μ) (ν:=ν)
  have hP := opposite_pairRankRisk hk hKN
    (truncatedQuantile_antitone μ (by norm_num) θ) (truncatedQuantile_antitone ν (by norm_num) θ)
    (truncatedQuantile_range μ (by norm_num) θ) (truncatedQuantile_range ν (by norm_num) θ)
  exact hO'.trans (hT.trans (add_le_add hP le_rfl))

end
end V8.RealModel.ScreenGrid