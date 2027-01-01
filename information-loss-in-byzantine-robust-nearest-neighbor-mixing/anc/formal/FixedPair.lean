import PlaneClose
import SmallKernel
import GraphGap
open Matrix Finset
noncomputable section
namespace NNM

variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem fixed_pair (W : ι → ι → ℝ) (H : Finset ι) (size : 3 ≤ H.card)
    (out : missing W (honestW H)) (D : ι → Sq ι) (r t : ℝ)
    (hr : 0 < r) (ht : 0 < t) (frame : ∀ i, (D i)ᵀ * D i = r • (1 : Sq ι))
    (distinct : Function.Injective D) :
    ∃ a : ℝ, 0 < a ∧ ∀ k : ℕ, 0 < k →
      ∃ X : ℝ → ι → Sq (ι ⊕ Tail k),
      (∀ s : ℝ, s^2 = 1 → Function.Injective (X s) ∧
        (∀ i, IsUnit (X s i) ∧ (X s i)ᵀ * X s i =
          blockPair (r • (1 : Sq ι)) ((tileScale k t)^2 • (1 : Sq (Tail k)))) ∧
        (∀ i j l, energy (D i-D j)+8*t^2 ≤ energy (D i-D l) →
          energy (X s i-X s j)+4*t^2 ≤ energy (X s i-X s l)) ∧
        (∑ i, honestW H i • X s i) =
          blockPair (∑ i, honestW H i • D i) ((tileScale k t*s*a) • (1 : Sq (Tail k)))) ∧
      (∀ i, (∑ j, W i j • X 1 j) = ∑ j, W i j • X (-1) j) ∧
      (∀ p : ι → ℝ, (∑ i, p i • X 1 i)ᵀ * (∑ i, p i • X 1 i) =
        (∑ i, p i • X (-1) i)ᵀ * (∑ i, p i • X (-1) i)) ∧
      (∑ i, honestW H i • X 1 i) ≠ ∑ i, honestW H i • X (-1) i := by
  obtain ⟨x,hx,a,small⟩ := small_kernel W _ out
  obtain ⟨y,z,q,hy,hz⟩ := plane_close H size x small
  refine ⟨_,a,?_⟩
  intro k hk
  let c := tileScale k t
  have pc : 0 < c := by unfold c tileScale; positivity
  refine ⟨fun s i => report k (D i) c s (x i) (y i) (z i),?_,
    graph_mixed k D c x y z W hx,all_gram k D c x y z,graph_distinct k hk D c pc x y z _ a⟩
  intro s hs
  refine ⟨?_,?_,fun i j l => cutoff_preserved k hk t s hs _ _ _ _ _ _ _ _ _ _ _ _ (q i) (q j) (q l),
    graph_mean k D c s x y z _ hy hz⟩
  · intro i j e
    apply distinct
    exact (fromBlocks_inj.mp e).1
  intro i
  refine ⟨report_unit _ _ _ _ _ _ _ r hs (frame i) (q i) hr.ne' pc.ne',?_⟩
  rw [report_gram _ _ _ _ _ _ _ hs,frame,q,mul_one]
end NNM
