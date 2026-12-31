import V8Math.ScreenGridCountLaw

open MeasureTheory ProbabilityTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

private theorem cell_interval_integral {a b : ℝ} (hab : a ≤ b)
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) :
    (∫ x, if x ∈ Ico a b then (1:ℝ) else 0 ∂uniformCoin)=b-a := by
  have h (x : ℝ) : (if x ∈ Ico a b then (1:ℝ) else 0) =
      (if x < b then (1:ℝ) else 0)-(if x < a then 1 else 0) := by
    by_cases hx : x < a
    · simp [hx,hx.trans_le hab,mem_Ico,not_le.mpr hx]
    · simp [hx,mem_Ico,le_of_not_gt hx]
  have hh (c : ℝ) : Integrable (fun x : ℝ => if x < c then (1:ℝ) else 0) uniformCoin :=
    (integrable_const _).indicator measurableSet_Iio
  simp_rw [h]
  rw [integral_sub (hh b) (hh a)]
  simp only [Ranks.coin_step ha 1 0,Ranks.coin_step hb 1 0,mul_one,mul_zero,add_zero]

theorem mixed_cappedCellCount_integral {n k : ℕ} (hk : 0 < k) {a b c d : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hc : c ∈ Icc 0 1) (hd : d ∈ Icc 0 1)
    (hab : a ≤ b) (hbc : b ≤ c) (hcd : c ≤ d) :
    (∫ y : Reports (n+1), cappedCellCount k a b y*cappedCellCount k c d y ∂uniformSample (n+1)) =
      (n+1:ℝ)*(b-a)*(cappedMoment n (k-1) 1 d-cappedMoment n (k-1) 1 c) := by
  let A := (Ico a b).indicator (fun _ : ℝ => (1:ℝ))
  let B := cappedCellCount (n:=n) (k-1) c d
  let F := fun z : ℝ × Reports n => A z.1*B z.2
  have hAm : Measurable A := measurable_const.indicator measurableSet_Ico
  have hBm : Measurable B := by
    unfold B cappedCellCount
    exact (((measurable_of_countable (fun j : ℕ => ((min (k-1) j:ℕ):ℝ))).comp
      (Ranks.below_meas measurable_id measurable_const))).sub
      ((measurable_of_countable (fun j : ℕ => ((min (k-1) j:ℕ):ℝ))).comp
      (Ranks.below_meas measurable_id measurable_const))
  have hFm : Measurable F := (hAm.comp measurable_fst).mul (hBm.comp measurable_snd)
  have hA : Integrable A uniformCoin :=
    (integrable_const (μ:=uniformCoin) (1:ℝ)).indicator measurableSet_Ico
  have hCell : (∫ x, A x ∂uniformCoin) = b-a := by
    apply _root_.Eq.trans _ (cell_interval_integral hab ha hb)
    apply integral_congr_ae (ae_of_all _ ?_)
    intro x
    by_cases hx : x ∈ Ico a b
    · dsimp only [A]; rw [indicator_of_mem hx,ite_eq_left hx]
    · dsimp only [A]; rw [indicator_of_notMem hx,ite_eq_right hx]
  have hB : Integrable B (uniformSample n) := cappedCellCount_integrable _ _ _
  have hF : Integrable F (uniformCoin.prod (uniformSample n)) := hA.mul_prod hB
  let G (i : Fin (n+1)) (y : Reports (n+1)) :=
    if y i ∈ Ico a b then B (fun j => y (i.succAbove j)) else 0
  have he (i : Fin (n+1)) (y : Reports (n+1)) :
      G i y = F (y i,fun j => y (i.succAbove j)) := by
    change (if y i ∈ Ico a b then B (fun j => y (i.succAbove j)) else 0) =
      A (y i)*B (fun j => y (i.succAbove j))
    by_cases hy : y i ∈ Ico a b
    · dsimp only [A]; rw [ite_eq_left hy,indicator_of_mem hy,one_mul]
    · dsimp only [A]; rw [ite_eq_right hy,indicator_of_notMem hy,zero_mul]
  have hi (i : Fin (n+1)) : Integrable (G i) (uniformSample (n+1)) := by
    have hg : G i = (fun y : Reports (n+1) => F (y i,fun j => y (i.succAbove j))) := funext (he i)
    rw [hg]
    exact (Ranks.split i).integrable_comp_of_integrable hF
  have hI (i : Fin (n+1)) : (∫ y, G i y ∂uniformSample (n+1)) =
      (b-a)*(cappedMoment n (k-1) 1 d-cappedMoment n (k-1) 1 c) := by
    simp_rw [he i]
    rw [← preserved_integral (Ranks.split i) hFm,show (∫ z, F z ∂uniformCoin.prod (uniformSample n)) =
      (∫ x, A x ∂uniformCoin)*(∫ y, B y ∂uniformSample n) from integral_prod_mul _ _,
      hCell,cappedCellCount_integral hc hd]
  simp_rw [mixed_cappedCellCount_pointwise hk hab hbc hcd]
  change (∫ y, ∑ i, G i y ∂uniformSample (n+1)) = _
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [hI,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  ring

end ScreenGrid
end
end V8.RealModel
