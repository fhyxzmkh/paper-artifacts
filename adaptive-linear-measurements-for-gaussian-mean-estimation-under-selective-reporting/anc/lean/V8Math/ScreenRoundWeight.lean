import V8Math.ScreenGridCutRounding
import V8Math.OrderEvent
import V8Math.OrderLp

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace V8.RealModel.ScreenGrid
noncomputable section

def cellHit (a b x : ℝ) : ℝ := if x ∈ Ico a b then 1 else 0

theorem cellHit_eq_indicator (a b x : ℝ) :
    cellHit a b x = (Ico a b).indicator (fun _ => (1:ℝ)) x := by
  by_cases h : x ∈ Ico a b <;> simp [cellHit,Set.indicator,h]

def cellCount {n : ℕ} (a b : ℝ) (z : Reports n) : ℝ := ∑ i, cellHit a b (z i)

theorem cellHit_meas (a b : ℝ) : Measurable (cellHit a b) :=
  Measurable.ite measurableSet_Ico measurable_const measurable_const

theorem cellHit_mem (a b x : ℝ) : cellHit a b x ∈ Icc (0:ℝ) 1 := by
  unfold cellHit
  split <;> simp

theorem cellCount_meas {n : ℕ} (a b : ℝ) : Measurable (cellCount (n := n) a b) :=
  Finset.measurable_sum _ fun i _ => (cellHit_meas _ _).comp (measurable_pi_apply i)

theorem cellCount_mem {n : ℕ} (a b : ℝ) (z : Reports n) : cellCount a b z ∈ Icc (0:ℝ) (n:ℝ) := by
  constructor
  · exact Finset.sum_nonneg fun i _ => (cellHit_mem a b (z i)).1
  · exact (Finset.sum_le_sum (fun i _ => (cellHit_mem a b (z i)).2)).trans_eq (by simp)

theorem coin_cell_mass {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) : uniformCoin.real (Ico a b) = b-a := by
  have hD : Disjoint (Iio a) (Ico a b) := Set.disjoint_left.mpr fun _ h g => h.not_ge g.1
  have hU : Iio a ∪ Ico a b = Iio b := by
    ext x
    constructor
    · rintro (h|h)
      · exact h.trans_le hab
      · exact h.2
    · intro h
      exact if h₁ : x < a then Or.inl h₁ else Or.inr ⟨le_of_not_gt h₁,h⟩
  have hA := measureReal_union (μ := uniformCoin) hD measurableSet_Ico
  rw [hU,Ranks.coin_prob ha,Ranks.coin_prob hb] at hA
  linarith only [hA]

theorem coin_cellHit_mean {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) : (∫ x, cellHit a b x ∂uniformCoin) = b-a := by
  simp_rw [cellHit_eq_indicator]
  rw [integral_indicator measurableSet_Ico,setIntegral_const,smul_eq_mul,mul_one,coin_cell_mass ha hb hab]

theorem cellCount_mean {n : ℕ} {a b : ℝ} (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1)
    (hab : a ≤ b) : (∫ z, cellCount (n := n) a b z ∂uniformSample n) = (n:ℝ)*(b-a) := by
  have hI (i : Fin n) : Integrable (fun z : Reports n => cellHit a b (z i)) (uniformSample n) :=
    Integrable.of_bound ((cellHit_meas _ _).comp (measurable_pi_apply i)).aestronglyMeasurable 1
      (ae_of_all _ fun z => by
        rw [Real.norm_of_nonneg (cellHit_mem _ _ _).1]
        exact (cellHit_mem _ _ _).2)
  have hc (i : Fin n) : (∫ z : Reports n, cellHit a b (z i) ∂uniformSample n) = b-a :=
    (preserved_integral (Ranks.coordinate i) (cellHit_meas _ _)).symm.trans (coin_cellHit_mean ha hb hab)
  unfold cellCount
  rw [integral_finsetSum _ (fun i _ => hI i)]
  simp [hc]
  ring

theorem cellCount_add {n : ℕ} {a b c : ℝ} (hab : a ≤ b) (hbc : b ≤ c) (z : Reports n) :
    cellCount a b z+cellCount b c z = cellCount a c z := by
  rw [cellCount,cellCount,← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  unfold cellHit
  by_cases h1 : z i < a
  · simp [mem_Ico,h1.not_ge,(h1.trans_le hab).not_ge]
  · by_cases h2 : z i < b
    · simp [mem_Ico,le_of_not_gt h1,h2,h2.trans_le hbc,h2.not_ge]
    · simp [mem_Ico,le_of_not_gt h1,le_of_not_gt h2,h2]

private theorem cellWeight_integral {n : ℕ} {a b : ℝ}
    {W : Reports (n+1) → ℝ} (mW : Measurable W)
    (hstable : ∀ (i : Fin (n+1)) (v : Reports n) {x : ℝ}, x ∈ Ico a b →
      W (i.insertNth x v) = W (i.insertNth a v))
    (i : Fin (n+1)) {s : Set ℝ} (ms : MeasurableSet s) (hs : s ⊆ Ico a b) :
    (∫ u, s.indicator (fun _ => (1:ℝ)) (u i)*W u ∂uniformSample (n+1)) =
      uniformCoin.real s * (∫ v : Reports n, W (i.insertNth a v) ∂uniformSample n) := by
  let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i
  let J := s.indicator (fun _ => (1:ℝ))
  let V (z : ℝ×Reports n) := J z.1*W (e.symm z)
  let W₀ (v : Reports n) := W (i.insertNth a v)
  have mV : Measurable V := ((measurable_const.indicator ms).comp measurable_fst).mul
    (mW.comp e.symm.measurable)
  have hM : MeasurePreserving e.symm (uniformCoin.prod (uniformSample n)) (uniformSample (n+1)) :=
    (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => uniformCoin) i).symm
  have he (z : ℝ×Reports n) : e.symm z = i.insertNth z.1 z.2 := rfl
  have hm : Measurable (fun u : Reports (n+1) => J (u i)*W u) :=
    ((measurable_const.indicator ms).comp (measurable_pi_apply i)).mul mW
  have hV (z : ℝ×Reports n) : V z = J z.1*W₀ z.2 := by
    unfold V J W₀
    rw [he]
    by_cases hz : z.1 ∈ s
    · rw [hstable i z.2 (hs hz)]
    · rw [indicator_of_notMem hz,zero_mul,zero_mul]
  calc
    _ = ∫ z, V z ∂uniformCoin.prod (uniformSample n) := by
      rw [preserved_integral hM hm]
      apply integral_congr_ae
      apply ae_of_all
      intro z
      simp [V,he,Fin.insertNth_apply_same]
    _ = _ := by
      simp_rw [hV]
      rw [integral_prod_mul,integral_indicator ms,setIntegral_const,smul_eq_mul,mul_one]

theorem cellCount_weight_distribution {n : ℕ} {a b t : ℝ} (hab : a < b)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc a b)
    {W : Reports (n+1) → ℝ} (mW : Measurable W) {C : ℝ} (hW : ∀ z, |W z| ≤ C)
    (hstable : ∀ (i : Fin (n+1)) (v : Reports n) {x : ℝ}, x ∈ Ico a b →
      W (i.insertNth x v) = W (i.insertNth a v)) :
    (∫ z, cellCount a t z*W z ∂uniformSample (n+1)) =
      ((t-a)/(b-a)) * ∫ z, cellCount a b z*W z ∂uniformSample (n+1) := by
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have hI (s : ℝ) (i : Fin (n+1)) :
      Integrable (fun z : Reports (n+1) => cellHit a s (z i)*W z) (uniformSample (n+1)) :=
    Integrable.of_bound (((cellHit_meas _ _).comp (measurable_pi_apply i)).mul mW).aestronglyMeasurable C
      (ae_of_all _ fun z => by
        rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (cellHit_mem _ _ _).1]
        exact (mul_le_mul_of_nonneg_right (cellHit_mem _ _ _).2 (abs_nonneg _)).trans (by simpa using hW z))
  have hOne (i : Fin (n+1)) :
      (∫ u, cellHit a t (u i)*W u ∂uniformSample (n+1)) =
        ((t-a)/(b-a)) * ∫ u, cellHit a b (u i)*W u ∂uniformSample (n+1) := by
    simp_rw [cellHit_eq_indicator]
    rw [cellWeight_integral mW hstable i measurableSet_Ico (Ico_subset_Ico_right ht.2)]
    change _ = ((t-a)/(b-a)) * ∫ u, (Ico a b).indicator (fun _ => (1:ℝ)) (u i)*W u ∂uniformSample (n+1)
    rw [cellWeight_integral mW hstable i measurableSet_Ico subset_rfl,
      coin_cell_mass ha ht' ht.1,coin_cell_mass ha hb hab.le]
    field_simp [sub_ne_zero.mpr hab.ne']
  unfold cellCount
  simp_rw [Finset.sum_mul]
  rw [integral_finsetSum _ (fun i _ => hI t i),integral_finsetSum _ (fun i _ => hI b i),
    Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => hOne i
end
end V8.RealModel.ScreenGrid
