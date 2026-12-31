import V8Math.AxisRefresh
import V8Math.GramPower

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {κ ι : Type} [Fintype κ] [Fintype ι] {B : κ → ι → ℝ}

omit [Fintype ι] in
theorem gram_diag (B : κ → ι → ℝ) (i : ι) : gramEntry B i i = leverage B i := by
  simp only [gramEntry,readColumn,rowRead,leverage,sq]

omit [Fintype ι] in
theorem gram_symm (B : κ → ι → ℝ) (i j : ι) : gramEntry B i j = gramEntry B j i :=
  rowRead_symm _ _

theorem gram_apply (B : κ → ι → ℝ) (w : ι → ℝ) (i : ι) :
    ∑ j, w j * gramEntry B i j = rowMix B (observeRows B w) i := by
  simp only [gramEntry,readColumn,rowMix,observeRows,rowRead,Finset.mul_sum,Finset.sum_mul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

theorem contraction_energy (ho : OrthoRows B) (w : ι → ℝ) :
    ∑ i, (observeRows B w i)^2 ≤ ∑ j, w j^2 := by
  let y := observeRows B w
  let z := rowMix B y
  have he : (∑ j, z j * w j) = ∑ i, y i^2 := by
    change rowRead (rowMix B y) w = _
    rw [rowRead_mix]
    exact Finset.sum_congr rfl fun i _ => (sq (y i)).symm
  have hx : (∑ j, (w j-z j)^2) =
      (∑ j, w j^2)+(∑ j, z j^2)-2*(∑ j, z j*w j) := by
    rw [← Finset.sum_add_distrib,Finset.mul_sum,← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  have hz : (∑ j, z j^2) = ∑ i, y i^2 := ortho_mix_energy ho y
  rw [he,hz] at hx
  have h0 : 0 ≤ ∑ j, (w j-z j)^2 := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change (∑ i, y i^2) ≤ _
  linarith only [hx,h0]

theorem gram_gap_nonneg (ho : OrthoRows B) (w : ι → ℝ) :
    0 ≤ ∑ i, (w i^2-w i*(∑ j, w j*gramEntry B i j)) := by
  simp_rw [gram_apply]
  rw [Finset.sum_sub_distrib]
  have he : (∑ i, w i * rowMix B (observeRows B w) i) =
      ∑ i, (observeRows B w i)^2 := by
    change rowRead w (rowMix B (observeRows B w)) = _
    rw [rowRead_symm,rowRead_mix]
    exact Finset.sum_congr rfl fun i _ => (sq (observeRows B w i)).symm
  rw [he]
  exact sub_nonneg.mpr (contraction_energy ho w)

end
end V8.RealModel
