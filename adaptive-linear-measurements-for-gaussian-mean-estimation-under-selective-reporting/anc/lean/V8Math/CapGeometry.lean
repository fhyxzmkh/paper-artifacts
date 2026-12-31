import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace V8.RealModel
noncomputable section

variable {ι κ ρ : Type} [Fintype ι] [Fintype κ] [Fintype ρ]

/-- An answer is an exact linear functional of the same input vector. -/
def rowRead (a x : ι → ℝ) : ℝ := ∑ i, a i * x i

def rowMix (a : κ → ι → ℝ) (w : κ → ℝ) (i : ι) : ℝ := ∑ j, w j * a j i

/-- Uniform cap on the whole span. No rank assumption, no padding by fresh rows. -/
def HalfCap (a : κ → ι → ℝ) : Prop :=
  ∀ (w : κ → ℝ) (i : ι), 2 * rowMix a w i ^ 2 ≤ ∑ l, rowMix a w l ^ 2

/-- This relation is symmetric by the definition, even for dependent rows. -/
def SameRowSpace (a : κ → ι → ℝ) (b : ρ → ι → ℝ) : Prop :=
  Set.range (rowMix a) = Set.range (rowMix b)

def OrthoRows (a : κ → ι → ℝ) : Prop := by
  classical
  exact ∀ j k, (∑ i, a j i * a k i) = (if j = k then (1:ℝ) else 0)

/-- The diagonal of BᵀB, for an orthonormal row basis B. -/
def leverage (a : κ → ι → ℝ) (i : ι) : ℝ := ∑ j, a j i ^ 2

theorem halfCap_congr {a : κ → ι → ℝ} {b : ρ → ι → ℝ}
    (e : SameRowSpace a b) : HalfCap a ↔ HalfCap b := by
  unfold SameRowSpace at e
  constructor
  · intro h w i
    obtain ⟨v,hv⟩ := (show rowMix b w ∈ Set.range (rowMix a) from
      e.symm ▸ Set.mem_range_self w)
    rw [← hv]
    exact h v i
  · intro h w i
    obtain ⟨v,hv⟩ := (show rowMix a w ∈ Set.range (rowMix b) from
      e ▸ Set.mem_range_self w)
    rw [← hv]
    exact h v i

theorem halfCap_of_matched {a : κ → ι → ℝ}
    (h : ∀ i, ∃ j, j ≠ i ∧ ∀ r, a r i = a r j) : HalfCap a := by
  classical
  intro w i
  obtain ⟨j,hji,he⟩ := h i
  have eq : rowMix a w i = rowMix a w j := by
    unfold rowMix
    exact Finset.sum_congr rfl (fun r _ => congrArg (w r * ·) (he r))
  have b := Finset.sum_le_sum_of_subset_of_nonneg
    (Finset.subset_univ ({j,i} : Finset ι))
    (f := fun k => rowMix a w k ^ 2) (fun k _ _ => sq_nonneg _)
  rw [Finset.sum_pair hji, ← eq, ← two_mul] at b
  exact b

theorem ortho_mix_energy {a : κ → ι → ℝ} (ha : OrthoRows a) (w : κ → ℝ) :
    (∑ i, rowMix a w i ^ 2) = ∑ j, w j ^ 2 := by
  classical
  calc
    _ = ∑ i, ∑ j, ∑ k, (w j * w k) * (a j i * a k i) := by
      simp only [rowMix, sq, Finset.sum_mul, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ =>
        Finset.sum_congr rfl fun k _ => ?_
      ring
    _ = ∑ j, ∑ k, (w j * w k) * ∑ i, a j i * a k i := by
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_comm]
      simp only [Finset.mul_sum]
    _ = _ := by
      unfold OrthoRows at ha
      simp [ha, sq]

theorem halfCap_iff_leverage {a : κ → ι → ℝ} (ha : OrthoRows a) :
    HalfCap a ↔ ∀ i, leverage a i ≤ 1/2 := by
  constructor
  · intro h i
    have e := h (fun j => a j i) i
    rw [ortho_mix_energy ha] at e
    have aux : rowMix a (fun j => a j i) i = leverage a i := by
      simp only [rowMix, leverage, sq]
    rw [aux] at e
    change 2 * leverage a i ^ 2 ≤ leverage a i at e
    nlinarith [sq_nonneg (leverage a i - 1/2)]
  · intro h w i
    rw [ortho_mix_energy ha]
    have b : (rowMix a w i)^2 ≤ (∑ j, w j ^ 2) * leverage a i :=
      Finset.sum_mul_sq_le_sq_mul_sq Finset.univ w (fun j => a j i)
    have c := mul_le_mul_of_nonneg_left (h i)
      (Finset.sum_nonneg (s := Finset.univ) (fun j _ => sq_nonneg (w j)))
    linarith

theorem halfCap_for_basis {a : κ → ι → ℝ} {b : ρ → ι → ℝ}
    (e : SameRowSpace a b) (hb : OrthoRows b) :
    HalfCap a ↔ ∀ i, leverage b i ≤ 1/2 :=
  (halfCap_congr e).trans (halfCap_iff_leverage hb)

theorem leverage_trace {a : κ → ι → ℝ} (h : OrthoRows a) :
    ∑ i, leverage a i = (Fintype.card κ : ℝ) := by
  unfold leverage
  rw [Finset.sum_comm]
  have d (j : κ) : ∑ i, a j i ^ 2 = 1 := by simpa [sq] using h j j
  simp [d]

theorem halfCap_rank {a : κ → ι → ℝ} (h : OrthoRows a) (cap : HalfCap a) :
    2 * Fintype.card κ ≤ Fintype.card ι := by
  have ht := Finset.sum_le_sum (s := Finset.univ) (fun i _ => (halfCap_iff_leverage h).mp cap i)
  rw [leverage_trace h] at ht
  simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] at ht
  have : (2 : ℝ) * Fintype.card κ ≤ Fintype.card ι := by linarith
  exact_mod_cast this

end
end V8.RealModel
