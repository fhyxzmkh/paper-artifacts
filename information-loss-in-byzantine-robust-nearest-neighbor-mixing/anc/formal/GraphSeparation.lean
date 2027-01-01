import OrderedFrame
import FixedPair
import PairLoss
import GraphLimit
open Filter Topology
open Matrix Finset
noncomputable section
namespace NNM

variable {ι : Type} [Fintype ι] [DecidableEq ι]

-- The input d only records strict comparisons. Ties need not be preserved.
theorem graph_separation (W : ι → ι → ℝ) (H : Finset ι) (size : 3 ≤ H.card)
    (out : missing W (honestW H)) (d : ι → ι → ℝ)
    (sym : ∀ i j, d i j = d j i) (diag : ∀ i, d i i = 0) (nn : ∀ i j, 0 ≤ d i j) :
    ∃ b t a : ℝ, 0 ≤ b ∧ 0 < t ∧ 0 < a ∧ Tendsto (graphRisk b t a) atTop (𝓝 1) ∧
    ∀ k : ℕ, 0 < k → ∃ X : ℝ → ι → Sq (ι ⊕ Tail k),
      (∀ s : ℝ, s^2 = 1 → Function.Injective (X s) ∧
        (∀ i, IsUnit (X s i) ∧ (X s i)ᵀ * X s i =
          blockPair (1 : Sq ι) ((tileScale k t)^2 • (1 : Sq (Tail k)))) ∧
        ∀ i j l, d i j < d i l →
          energy (X s i-X s j)+4*t^2 ≤ energy (X s i-X s l)) ∧
      (∀ i, (∑ j, W i j • X 1 j) = ∑ j, W i j • X (-1) j) ∧
      (∀ p : ι → ℝ, (∑ i, p i • X 1 i)ᵀ * (∑ i, p i • X 1 i) =
        (∑ i, p i • X (-1) i)ᵀ * (∑ i, p i • X (-1) i)) ∧
      (∑ i, honestW H i • X 1 i) ≠ (∑ i, honestW H i • X (-1) i) ∧
      pair_loss (∑ i, honestW H i • X 1 i) (∑ i, honestW H i • X (-1) i)
        (b+signal t a k) (graphRisk b t a k) := by
  obtain ⟨i,_⟩ := card_pos.mp (show 0 < H.card by omega)
  have : Nonempty ι := ⟨i⟩
  obtain ⟨D,inj,unit,ord⟩ := ordered_frame d sym diag nn
  obtain ⟨t,pt,margin⟩ := uniform_margin D
  obtain ⟨a,pa,build⟩ := fixed_pair W H size out D 1 t zero_lt_one pt
    (fun j => by rw [one_smul,unit]) inj
  obtain ⟨b,pb,best⟩ := best_exists (∑ j, honestW H j • D j)
  refine ⟨b,t,a,pb,pt,pa,risk_limit b t a pb pt pa,?_⟩
  intro k hk
  obtain ⟨X,geom,mix,allg,ne⟩ := build k hk
  refine ⟨X,?_,mix,allg,ne,?_⟩
  · intro s hs
    obtain ⟨u,v,g,_⟩ := geom s hs
    exact ⟨u,by simpa only [one_smul] using v,fun i j l h => g i j l (margin i j l (ord i j l h))⟩
  have p : 0 < b + tileScale k t * a * (Fintype.card (Tail k) : ℝ) := by
    rw [tile_signal k hk]; unfold signal; positivity
  have e := exact_pair (J := Tail k) _ b _ best (by unfold tileScale; positivity) p
  rw [tile_signal k hk] at e
  rw [(geom 1 (by norm_num)).2.2.2,(geom (-1) (by norm_num)).2.2.2]
  rw [mul_right_comm (tileScale k t) (1:ℝ) a,mul_right_comm (tileScale k t) (-1:ℝ) a]
  exact e
end NNM
