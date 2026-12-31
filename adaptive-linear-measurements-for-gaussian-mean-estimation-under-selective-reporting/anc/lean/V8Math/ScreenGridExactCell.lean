import V8Math.ScreenGridMomentAggregation

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 400000

namespace V8.RealModel.ScreenGrid
noncomputable section

def gridArgument (N i : ℕ) : ℝ := (cellMassNumerator i:ℝ)/cellMassDenominator N

theorem cellMassNumerator_mono : Monotone cellMassNumerator := by
  intro i j h
  exact Nat.mul_le_mul_left 100 (Nat.pow_le_pow_left h 2)

theorem gridArgument_mono (N : ℕ) : Monotone (gridArgument N) := by
  intro i j hij
  exact div_le_div_of_nonneg_right (by exact_mod_cast cellMassNumerator_mono hij) (Nat.cast_nonneg _)

theorem gridArgument_mem {N i : ℕ} (hN : 0 < N)
    (hi : cellMassNumerator i ≤ cellMassDenominator N) :
    gridArgument N i ∈ Icc (0:ℝ) 1 := by
  have hden : 0 < (cellMassDenominator N:ℝ) :=
    by exact_mod_cast (show 0 < cellMassDenominator N from Nat.mul_pos hN (by decide))
  exact ⟨div_nonneg (Nat.cast_nonneg _) hden.le,(div_le_one hden).2 (by exact_mod_cast hi)⟩

theorem gridArgument_scaled_width {N i j : ℕ} (hN : 0 < N) (hij : i ≤ j) :
    (N:ℝ)*(gridArgument N j-gridArgument N i)*(gridDenominator:ℝ) =
      ((cellMassNumerator j-cellMassNumerator i:ℕ):ℝ) := by
  have hNat := cellMassNumerator_mono hij
  have hN' : (N:ℝ) ≠ 0 := by exact_mod_cast hN.ne'
  have hD : (rowsPerGrid:ℝ) ≠ 0 := by norm_num [rowsPerGrid]
  unfold gridArgument gridDenominator cellMassDenominator
  push_cast [Nat.cast_sub hNat]
  field_simp [hN',hD]

def actualGridCellTotal (N k i v : ℕ) (u : Reports N) : ℝ :=
  v*cappedCellCount k (gridArgument N i) (gridArgument N (i+1)) u

theorem actualGridCellTotal_meas (N k i v : ℕ) :
    Measurable (actualGridCellTotal N k i v) := by
  have h (t : ℝ) : Measurable (fun u : Reports N => ((min k (Ranks.below u t):ℕ):ℝ)) :=
    (measurable_of_countable (fun j : ℕ => ((min k j:ℕ):ℝ))).comp
      (Ranks.below_meas measurable_id measurable_const)
  exact ((h _).sub (h _)).const_mul _

theorem actualGridCellTotal_bound (N k i v : ℕ) (u : Reports N) :
    |actualGridCellTotal N k i v u| ≤ (v:ℝ)*k := by
  have q (t : ℝ) : ((min k (Ranks.below u t):ℕ):ℝ) ∈ Icc (0:ℝ) (k:ℝ) :=
    ⟨Nat.cast_nonneg _,by exact_mod_cast min_le_left k (Ranks.below u t)⟩
  have h : |cappedCellCount k (gridArgument N i) (gridArgument N (i+1)) u| ≤ (k:ℝ) := by
    apply abs_le.mpr
    unfold cappedCellCount
    exact ⟨by linarith only [(q (gridArgument N (i+1))).1,(q (gridArgument N i)).2],
      by linarith only [(q (gridArgument N (i+1))).2,(q (gridArgument N i)).1]⟩
  unfold actualGridCellTotal
  rw [abs_mul,abs_of_nonneg (show 0 ≤ (v:ℝ) by positivity)]
  exact mul_le_mul_of_nonneg_left h (Nat.cast_nonneg _)

theorem actualGridCellTotal_memLp (N k i v : ℕ) :
    MemLp (actualGridCellTotal N k i v) 2 (uniformSample N) :=
  MemLp.of_bound (actualGridCellTotal_meas N k i v).aestronglyMeasurable ((v:ℝ)*k)
    (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact actualGridCellTotal_bound N k i v u)

theorem actualGridCellTotal_mean (N k i v : ℕ) :
    (actualGridCell N k i v).mean =
      (∫ u, actualGridCellTotal N k i v u ∂uniformSample N)*momentScale := by
  unfold actualGridCell actualGridCellTotal gridArgument
  simp only [integral_const_mul]
  ring

theorem actualGridCellTotal_second (N k i v : ℕ) :
    (actualGridCell N k i v).square =
      (∫ u, (actualGridCellTotal N k i v u)^2 ∂uniformSample N)*(momentScale*gridDenominator) := by
  unfold actualGridCell actualGridCellTotal gridArgument
  simp only [mul_pow,integral_const_mul]
  ring

theorem actualGridCells_cross {n k i j : ℕ} (hk : 0 < k) (hij : i < j)
    (hJ : cellMassNumerator (j+1) ≤ cellMassDenominator (n+1)) (v w : ℕ) :
    (∫ u, actualGridCellTotal (n+1) k i v u*actualGridCellTotal (n+1) k j w u ∂uniformSample (n+1))*
          (momentScale*gridDenominator) =
      (actualGridCell (n+1) k i v).width*(actualGridCell (n+1) k j w).shifted := by
  let N := n+1
  let a := gridArgument N i
  let b := gridArgument N (i+1)
  let c := gridArgument N j
  let d := gridArgument N (j+1)
  have hN : 0 < N := Nat.succ_pos _
  have hB : cellMassNumerator (i+1) ≤ cellMassDenominator N :=
    (cellMassNumerator_mono (Nat.succ_le_succ hij.le)).trans hJ
  have hA : cellMassNumerator i ≤ cellMassDenominator N :=
    (cellMassNumerator_mono (Nat.le_succ i)).trans hB
  have hC : cellMassNumerator j ≤ cellMassDenominator N :=
    (cellMassNumerator_mono (Nat.le_succ j)).trans hJ
  let Z := cappedMoment n (k-1) 1 d-cappedMoment n (k-1) 1 c
  have he : (∫ u, cappedCellCount k a b u*cappedCellCount k c d u ∂uniformSample N) =
      (N:ℝ)*(b-a)*Z := by
    simpa only [N,Nat.cast_add,Nat.cast_one] using mixed_cappedCellCount_integral (n := n) hk (gridArgument_mem hN hA) (gridArgument_mem hN hB)
      (gridArgument_mem hN hC) (gridArgument_mem hN hJ)
      (gridArgument_mono N i.le_succ) (gridArgument_mono N (Nat.succ_le_of_lt hij)) (gridArgument_mono N j.le_succ)
  have hWidth : (N:ℝ)*(b-a)*(gridDenominator:ℝ) =
      ((cellMassNumerator (i+1)-cellMassNumerator i:ℕ):ℝ) := gridArgument_scaled_width hN i.le_succ
  change (∫ u, ((v:ℝ)*cappedCellCount k a b u)*((w:ℝ)*cappedCellCount k c d u)
        ∂uniformSample N)*(momentScale*gridDenominator) =
      ((v:ℝ)*((cellMassNumerator (i+1)-cellMassNumerator i:ℕ):ℝ))*((w:ℝ)*(Z*momentScale))
  have hh (u : Reports N) :
      ((v:ℝ)*cappedCellCount k a b u)*((w:ℝ)*cappedCellCount k c d u) =
        ((v:ℝ)*w)*(cappedCellCount k a b u*cappedCellCount k c d u) := by ring
  simp_rw [hh]
  rw [integral_const_mul,he,← hWidth]
  dsimp only [Z,N,a,b,c,d]
  push_cast
  ring

end
end V8.RealModel.ScreenGrid
