import V8Math.ScreenPairRankRisk
import V8Math.ScreenGridAverage

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 420000

namespace V8.RealModel.ScreenGrid
noncomputable section

open Ranks

theorem average_ae_congr_profile {n : ℕ} (k : ℕ) {f g : ℝ → ℝ}
    (h : f =ᵐ[uniformCoin] g) :
    Ranks.average (n := n) k f =ᵐ[uniformSample n] Ranks.average k g := by
  have hh : ∀ᵐ u ∂uniformSample n, ∀ i, f (u i) = g (u i) :=
    ae_all_iff.mpr fun i => (coordinate i).quasiMeasurePreserving.ae h
  filter_upwards [hh] with u hu
  unfold Ranks.average total
  congr 1
  exact Finset.sum_congr rfl fun j _ => congrArg (fun x => entry k j*x) (hu (Tuple.sort u j))

theorem pairRankRisk_ae_congr {n k : ℕ} {ρ : ℝ} {f g l h : ℝ → ℝ}
    (hf : f =ᵐ[uniformCoin] l) (hg : g =ᵐ[uniformCoin] h) :
    pairRankRisk n k ρ f g = pairRankRisk n k ρ l h := by
  have hF := average_ae_congr_profile (n := n) k hf
  have hG := average_ae_congr_profile (n := n) k hg
  have sf : (fun u => (Ranks.average (n := n) k f u)^2) =ᵐ[uniformSample n]
      (fun u => (Ranks.average k l u)^2) := by
    filter_upwards [hF] with u hu
    exact congrArg (fun x : ℝ => x^2) hu
  have sg : (fun u => (Ranks.average (n := n) k g u)^2) =ᵐ[uniformSample n]
      (fun u => (Ranks.average k h u)^2) := by
    filter_upwards [hG] with u hu
    exact congrArg (fun x : ℝ => x^2) hu
  unfold pairRankRisk
  rw [integral_congr_ae hF,integral_congr_ae hG,integral_congr_ae sf,integral_congr_ae sg]

def gridCutCellValue {ι : Type*} (_a b low high : ι → ℝ) (cut : ℝ) (i : ι) :=
  if b i ≤ cut then high i else low i

theorem gridCut_profile_ae {ι : Type} [Fintype ι] {E cut : ℝ} (hcut : cut ≤ E)
    (a b low high : ι → ℝ) {l h : ℝ → ℝ}
    (hCover : ∀ x ∈ Ico (0:ℝ) E, ∃ i, x ∈ Ico (a i) (b i))
    (hDisj : ∀ {i j}, i ≠ j → Disjoint (Ico (a i) (b i)) (Ico (a j) (b j)))
    (hRight : ∀ i, b i ≤ E) (hSep : ∀ i, cut ≤ a i ∨ b i ≤ cut)
    (hL : ∀ i, ∀ x ∈ Ico (a i) (b i), l x = low i)
    (hH : ∀ i, ∀ x ∈ Ico (a i) (b i), h x = high i)
    (hOut : ∀ x, E ≤ x → l x = 0) :
    cutProfile cut l h =ᵐ[uniformCoin] gridProfile a b (gridCutCellValue a b low high cut) := by
  classical
  filter_upwards [coin_interior] with x hx
  by_cases hxe : x < E
  · obtain ⟨i,hi⟩ := hCover x ⟨hx.1.le,hxe⟩
    unfold gridProfile
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ _)]
    · rcases hSep i with hf|hf
      · have hxc : ¬x < cut := (hf.trans hi.1).not_gt
        have hib : ¬b i ≤ cut := fun hb => hi.2.not_ge (hb.trans (hf.trans hi.1))
        simp only [cutProfile,ite_eq_right hxc,gridCutCellValue,ite_eq_right hib,ite_eq_left hi,mul_one,hL i _ hi]
      · have hxc := hi.2.trans_le hf
        simp only [cutProfile,ite_eq_left hxc,gridCutCellValue,ite_eq_left hf,ite_eq_left hi,mul_one,hH i _ hi]
    · intro j _ hj
      have hn : x ∉ Ico (a j) (b j) := fun h => (disjoint_left.mp (hDisj hj)) h hi
      simp only [ite_eq_right hn,mul_zero]
  · have hE := le_of_not_gt hxe
    have hxc : ¬x < cut := (hcut.trans hE).not_gt
    simp only [cutProfile,ite_eq_right hxc,hOut x hE]
    unfold gridProfile
    symm
    refine Finset.sum_eq_zero fun i _ => ?_
    have hn : x ∉ Ico (a i) (b i) := fun hi => hi.2.not_ge ((hRight i).trans hE)
    simp only [ite_eq_right hn,mul_zero]

end
end V8.RealModel.ScreenGrid
