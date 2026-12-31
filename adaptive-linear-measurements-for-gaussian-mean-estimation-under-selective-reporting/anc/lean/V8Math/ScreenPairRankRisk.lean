import V8Math.OrderLp
import V8Math.OrderLinear
import V8Math.ScreenGridCutShape

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace V8.RealModel.ScreenGrid
noncomputable section

open Ranks

theorem rankAverage_range {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {f : ℝ → ℝ} {C : ℝ} (hf : ∀ x, f x ∈ Icc 0 C) (u : Reports n) :
    Ranks.average k f u ∈ Icc 0 C := by
  have hn : 0 < (n:ℝ) := by exact_mod_cast hk.trans_le hkn
  have hCut : Cut n k ((k:ℝ)/n) := ⟨hk,hkn,by rw [mul_div_cancel₀ _ hn.ne']⟩
  have hmono {p q : ℝ → ℝ} (hh : ∀ x, p x ≤ q x) : Ranks.average k p u ≤ Ranks.average k q u := by
    unfold Ranks.average total
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hh _) (entry_bounds _ _).1
  exact ⟨(hCut.constant 0 u).ge.trans (hmono (fun x => (hf x).1)),
    (hmono (fun x => (hf x).2)).trans (hCut.constant C u).le⟩

theorem rankAverage_memLp {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n)
    {f : ℝ → ℝ} {C : ℝ} (mf : Measurable f) (hf : ∀ x, f x ∈ Icc 0 C) :
    MemLp (Ranks.average (n := n) k f) 2 (uniformSample n) :=
  MemLp.of_bound (average_meas n k mf).aestronglyMeasurable C (ae_of_all _ fun u => by
    have h := rankAverage_range hk hkn hf u
    rw [Real.norm_of_nonneg h.1]
    exact h.2)

def pairRankRisk (n k : ℕ) (ρ : ℝ) (f g : ℝ → ℝ) :=
  pairRiskFormula ρ (∫ u, Ranks.average k f u ∂uniformSample n)
    (∫ u, Ranks.average k g u ∂uniformSample n)
    (∫ u, (Ranks.average k f u)^2 ∂uniformSample n)
    (∫ u, (Ranks.average k g u)^2 ∂uniformSample n)

theorem pairRankRisk_comm (n k : ℕ) (ρ : ℝ) (f g : ℝ → ℝ) :
    pairRankRisk n k ρ f g = pairRankRisk n k ρ g f := by
  unfold pairRankRisk pairRiskFormula
  ring

theorem pairRankRisk_eq_variances {n k : ℕ} (ρ : ℝ) {f g : ℝ → ℝ}
    (hF : MemLp (Ranks.average (n := n) k f) 2 (uniformSample n))
    (hG : MemLp (Ranks.average (n := n) k g) 2 (uniformSample n)) :
    let P := uniformSample n
    let F : Reports n → ℝ := Ranks.average k f
    let G : Reports n → ℝ := Ranks.average k g
    pairRankRisk n k ρ f g =
      (((∫ u, F u ∂P)-(∫ u, G u ∂P))^2+(1+ρ)*(variance F P+variance G P))/4 := by
  dsimp only
  rw [variance_eq_sub hF,variance_eq_sub hG]
  simp only [Pi.pow_apply]
  unfold pairRankRisk pairRiskFormula
  ring

end
end V8.RealModel.ScreenGrid
