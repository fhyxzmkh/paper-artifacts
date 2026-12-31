import V8Math.SchurHermite
import V8Math.BatchGeometry

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {A : Fin n → I → ℝ} {r s : ℝ}

theorem leftover_apply (A : Fin n → I → ℝ) (i : I) (x : I → ℝ) :
    rowRead (leftoverRow A i) x = (x-spanPart A x) i := by
  rw [leftoverRow,rowRead_sub,rowRead_unit,Pi.sub_apply,spanPart_read]
  rfl

theorem mix_leftover (h : OrthoBlock A) (x : I → ℝ) :
    rowMix (leftoverRow A) x = residualMap A x := by
  funext i
  rw [← rowRead_unit i (rowMix (leftoverRow A) x),rowRead_symm,rowRead_mix]
  have he : (fun k => rowRead (leftoverRow A k) (unitRow i)) = residualMap A (unitRow i) := by
    funext k
    rw [leftover_apply,h.residual]
  rw [he,← (residualMap_spec A).symmetric,rowRead_symm,rowRead_unit]

theorem mix_postRow (h : OrthoBlock A) (x : I → ℝ) (r s : ℝ) :
    rowMix (fun i => postRow A i r s) x = joinVector (r • residualMap A x) (s • x) := by
  funext j
  rcases j with k|k
  · rw [← mix_leftover h x]
    change (∑ i, x i*(r*leftoverRow A i k)) = r*∑ i, x i*leftoverRow A i k
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => by ring
  · classical
    change (∑ i, x i*(s*unitRow i k)) = s*x k
    simp [unitRow,mul_comm]

theorem postRow_gram (h : OrthoBlock A) (hrs : r^2+s^2=1) :
    GramBound (fun i => postRow A i r s) (fun _ => 1) := by
  intro x
  simp only [gram_mix,mix_postRow h,one_mul,← vectorEnergy_eq]
  rw [vectorEnergy,rowRead_join,← vectorEnergy,← vectorEnergy,vectorEnergy_scale,vectorEnergy_scale]
  have he : vectorEnergy (residualMap A x) ≤ vectorEnergy x := by
    linarith only [pathProjection_energy A x,vectorEnergy_nonneg (pathProjection A x)]
  linarith only [mul_le_mul_of_nonneg_left he (sq_nonneg r),congrArg (· * vectorEnergy x) hrs]

def postAxis (A : Fin n → I → ℝ) (r s : ℝ) (i : I) := axisOf (postRow A i r s)

theorem postAxis_unit (h : OrthoBlock A) (hrs : r^2+s^2=1) (hr : r^2 < 1) (i : I) :
    rowRead (postAxis A r s i) (postAxis A r s i) = 1 := by
  apply axisOf_unit
  intro he
  have hh := postRow_norm h i hrs
  rw [he] at hh
  have hz : rowRead (0 : I ⊕ I → ℝ) 0 = 0 := by simp [rowRead]
  exact (postRow_positive h i hr).ne (hz.symm.trans hh)

theorem postAxis_gram (h : OrthoBlock A) (hrs : r^2+s^2=1) :
    GramBound (postAxis A r s) (fun i => (1-r^2*leverage A i)⁻¹) := by
  have he := (postRow_gram h hrs).scale (fun i => (normRow (postRow A i r s))⁻¹)
  simp only [one_mul,inv_pow,normRow_sq,fun i => postRow_norm h i hrs] at he
  exact he

theorem postAxis_read (h : OrthoBlock A) (hrs : r^2+s^2=1) (i : I) (x : I ⊕ I → ℝ) :
    rowRead (postRow A i r s) x = √(1-r^2*leverage A i) * rowRead (postAxis A r s i) x := by
  rw [← postRow_norm h i hrs,postAxis,← normRow,
    ← rowRead_scale,axisOf_recover]

end
end V8.RealModel
