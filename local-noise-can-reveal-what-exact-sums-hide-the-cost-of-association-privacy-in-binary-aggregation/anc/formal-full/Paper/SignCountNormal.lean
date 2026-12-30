import Paper.LatticeJitterLimit
import Paper.ScalarRisk.Count

set_option autoImplicit false

namespace Paper

open MeasureTheory Filter
open scoped Topology

theorem latticeJitterDensity_translate {α : Type*} [Fintype α]
    (p : α → ℝ) (X : α → ℤ) (a d h z : ℝ) :
    latticeJitterDensity p X (a+h) d z = latticeJitterDensity p X a d (z-h) := by
  unfold latticeJitterDensity
  apply Finset.sum_congr rfl
  intro i _
  have hm : z ∈ latticeCell (a+h) d (X i) ↔ z-h ∈ latticeCell a d (X i) := by
    unfold latticeCell
    simp only [Set.mem_Ico]
    constructor <;> rintro ⟨hl,hu⟩ <;> exact ⟨by linarith only [hl],by linarith only [hu]⟩
  by_cases hs : z ∈ latticeCell (a+h) d (X i)
  · rw [Set.indicator_of_mem hs, Set.indicator_of_mem (hm.mp hs)]
  · rw [Set.indicator_of_notMem hs, Set.indicator_of_notMem (fun hz => hs (hm.mpr hz))]

noncomputable def signNormalizedCenter (n : ℕ) (m : Fin n → ℝ) : ℝ :=
  (∑ i, m i) / Real.sqrt n

noncomputable def signUncenteredOrigin (n : ℕ) : ℝ := -(n : ℝ) / Real.sqrt n

noncomputable def signCountJitterDensity (n : ℕ) (m : Fin n → ℝ) :=
  latticeJitterDensity (fun y : Fin n → Bool => ∏ i, signedBitWeight (m i) (y i))
    (fun y => ((binaryCount y).val : ℤ)) (signUncenteredOrigin n) (signLatticeSpacing n)

theorem signCountJitterDensity_translate (n : ℕ) (m : Fin n → ℝ) (z : ℝ) :
    signCountJitterDensity n m z = independentSignJitterDensity n m (z-signNormalizedCenter n m) := by
  have h : signUncenteredOrigin n = signLatticeOrigin n m + signNormalizedCenter n m := by
    unfold signUncenteredOrigin signLatticeOrigin signNormalizedCenter
    ring
  unfold signCountJitterDensity independentSignJitterDensity
  rw [h, latticeJitterDensity_translate]

noncomputable def signCountNormalL1 (n : ℕ) (m : Fin n → ℝ) : ℝ :=
  ∫ z, |signCountJitterDensity n m z - standardNormalDensity (z-signNormalizedCenter n m)|

theorem signCountNormalL1_eq (n : ℕ) (m : Fin n → ℝ) :
    signCountNormalL1 n m = ∫ z, |independentSignJitterDensity n m z - standardNormalDensity z| := by
  unfold signCountNormalL1
  simp_rw [signCountJitterDensity_translate]
  exact integral_sub_right_eq_self (fun z => |independentSignJitterDensity n m z - standardNormalDensity z|) _

theorem signCountNormalL1_tendsto_zero {n : ℕ → ℕ} (m : ∀ j, Fin (n j) → ℝ)
    (u : ℕ → ℝ) (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0))
    (hM : ∀ j i, |m j i| ≤ u j) :
    Tendsto (fun j => signCountNormalL1 (n j) (m j)) atTop (𝓝 0) := by
  simp_rw [signCountNormalL1_eq]
  exact independentSignJitterDensity_L1_tendsto_zero m u hn hu hM

theorem signCountNormalL1_uniform {n : ℕ → ℕ} (u : ℕ → ℝ)
    (hn : Tendsto n atTop atTop) (hu : Tendsto u atTop (𝓝 0)) (hu₀ : ∀ j, 0 ≤ u j)
    {τ : ℝ} (hτ : 0 < τ) :
    ∀ᶠ j in atTop, ∀ m : Fin (n j) → ℝ, (∀ i, |m i| ≤ u j) →
      signCountNormalL1 (n j) m < τ := by
  classical
  let P (j : ℕ) (m : Fin (n j) → ℝ) := (∀ i, |m i| ≤ u j) ∧ τ ≤ signCountNormalL1 (n j) m
  let m (j : ℕ) : Fin (n j) → ℝ := if h : ∃ m, P j m then Classical.choose h else 0
  have hM (j : ℕ) (i : Fin (n j)) : |m j i| ≤ u j := by
    unfold m
    split
    next h => exact (Classical.choose_spec h).1 i
    next h => simpa only [Pi.zero_apply,abs_zero] using hu₀ j
  have hL := (signCountNormalL1_tendsto_zero m u hn hu hM).eventually (gt_mem_nhds hτ)
  filter_upwards [hL] with j hj q hq
  by_contra! hq'
  have h : ∃ m, P j m := ⟨q,hq,hq'⟩
  have hh := (Classical.choose_spec h).2
  have hdef : m j = Classical.choose h := by unfold m; rw [dite_eq_left h]
  rw [← hdef] at hh
  exact (not_lt_of_ge hh) hj

end Paper
