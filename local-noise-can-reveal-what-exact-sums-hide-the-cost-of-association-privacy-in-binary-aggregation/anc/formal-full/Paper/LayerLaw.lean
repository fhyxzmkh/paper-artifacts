import Paper.AverageMask
import Mathlib.Data.Finset.Powerset

set_option autoImplicit false

namespace Paper

variable {T : ℕ}

def negativeCoordinates (u : Row T) : Finset (Fin T) :=
  Finset.univ.filter fun t => u t = false

def rowNegativeEquiv (T : ℕ) : Row T ≃ Finset (Fin T) where
  toFun := negativeCoordinates
  invFun J t := !decide (t ∈ J)
  left_inv u := by
    funext t
    cases hu : u t <;> simp [negativeCoordinates, hu]
  right_inv J := by
    ext t
    simp [negativeCoordinates]

def layerIndex (u : Row T) : Fin (T + 1) :=
  ⟨(negativeCoordinates u).card, Nat.lt_succ_of_le (by
    simpa [negativeCoordinates] using Finset.card_filter_le Finset.univ (fun t => u t = false))⟩

private def setLayerIndex (J : Finset (Fin T)) : Fin (T + 1) :=
  ⟨J.card, Nat.lt_succ_of_le (by simpa using J.card_le_univ)⟩

private theorem card_layer (k : Fin (T + 1)) :
    (Finset.univ.filter fun J : Finset (Fin T) => setLayerIndex J = k).card =
      T.choose k.val := by
  have h : (Finset.univ.filter fun J : Finset (Fin T) => setLayerIndex J = k) =
      (Finset.univ : Finset (Fin T)).powersetCard k.val := by
    ext J
    simp [Finset.mem_powersetCard, Fin.ext_iff, setLayerIndex]
  rw [h, Finset.card_powersetCard, Finset.card_univ, Fintype.card_fin]

theorem sum_by_layers (f : Fin (T + 1) → ℝ) :
    ∑ u : Row T, f (layerIndex u) = ∑ k : Fin (T + 1), (T.choose k.val : ℝ) * f k := by
  classical
  have he := Fintype.sum_equiv (rowNegativeEquiv T) (fun u => f (layerIndex u))
    (fun J => f (setLayerIndex J)) (fun _ => rfl)
  rw [he]
  calc
    _ = ∑ J : Finset (Fin T), ∑ k : Fin (T + 1), if setLayerIndex J = k then f k else 0 := by
      simp
    _ = _ := by
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro k _
      rw [← Finset.sum_filter, Finset.sum_const, card_layer, nsmul_eq_mul]

noncomputable def layerMask (density : Fin (T + 1) → ℝ) (hpos : ∀ k, 0 ≤ density k)
    (hm : ∑ k, (T.choose k.val : ℝ) * density k = (2 : ℝ) ^ T) : MaskLaw T where
  weight u := density (layerIndex u) / (2 : ℝ) ^ T
  nonneg u := div_nonneg (hpos (layerIndex u)) (by positivity)
  mass := by
    rw [← Finset.sum_div, sum_by_layers, hm]
    exact div_self (by positivity)

theorem layerMask_density (f : Fin (T + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hm : ∑ k, (T.choose k.val : ℝ) * f k = (2 : ℝ) ^ T) (u : Row T) :
    (layerMask f hf hm).density u = f (layerIndex u) := by
  simp only [MaskLaw.density, layerMask, cube_card, Nat.cast_pow, Nat.cast_ofNat]
  field_simp

theorem layerMask_pureLDP_of_bounds (f : Fin (T + 1) → ℝ) (hf : ∀ k, 0 ≤ f k)
    (hm : ∑ k, (T.choose k.val : ℝ) * f k = (2 : ℝ) ^ T)
    (a b ε : ℝ) (ha : ∀ k, a ≤ f k) (hb : ∀ k, f k ≤ b)
    (hε : b ≤ Real.exp ε * a) :
    PureLDP (layerMask f hf hm).channel ε := by
  apply (MaskLaw.channel_pureLDP_iff (layerMask f hf hm) ε).2
  intro u v
  have h := (hb (layerIndex u)).trans (hε.trans
    (mul_le_mul_of_nonneg_left (ha (layerIndex v)) (Real.exp_nonneg ε)))
  change f (layerIndex u) / (2 : ℝ) ^ T ≤ Real.exp ε * (f (layerIndex v) / (2 : ℝ) ^ T)
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right h (by positivity)

end Paper