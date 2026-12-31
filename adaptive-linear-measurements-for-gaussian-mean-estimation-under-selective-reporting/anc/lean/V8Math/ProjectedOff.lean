import V8Math.FixedProjection
import V8Math.ProxyMatrix

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Classical
set_option autoImplicit false

namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ}

private theorem row_energy_sub_of_orthogonal {u v : I → ℝ} (h : rowRead u v = 0) :
    vectorEnergy (u-v) = vectorEnergy u + vectorEnergy v := by
  unfold vectorEnergy
  rw [rowRead_sub, rowRead_snd_sub, rowRead_snd_sub, rowRead_symm v u, h]
  ring

/-- The off-diagonal part of the orthogonal row projection has operator norm at most one. -/
theorem projected_off_contract (ho : OrthoRows B) (x : I → ℝ) :
    vectorEnergy (fun j => ∑ i ∈ Finset.univ.erase j, gramEntry B j i * x i) ≤ vectorEnergy x := by
  let d : I → ℝ := fun i => leverage B i * x i
  have hcross (z w : I → ℝ) : rowRead (spanPart B z) (w-spanPart B w) = 0 := by
    rw [rowRead_snd_sub, ← spanPart_symm, ho.block.spanPart_idem, sub_self]
  have hsplit (z : I → ℝ) :
      vectorEnergy (spanPart B z) + vectorEnergy (z-spanPart B z) = vectorEnergy z := by
    have h := hcross z z
    rw [rowRead_snd_sub] at h
    unfold vectorEnergy
    rw [rowRead_sub, rowRead_snd_sub, rowRead_snd_sub, rowRead_symm z (spanPart B z)]
    linarith only [h]
  have hempty : (fun j => ∑ i ∈ Finset.univ.erase j, gramEntry B j i * x i) = spanPart B x-d := by
    funext j
    rw [Pi.sub_apply]
    have h := Finset.sum_erase_add Finset.univ (fun i => gramEntry B j i * x i) (Finset.mem_univ j)
    rw [gram_diag] at h
    simp_rw [mul_comm (gramEntry B j _)] at h
    rw [gram_apply] at h
    calc
      _ = ∑ i ∈ Finset.univ.erase j, x i * gramEntry B j i :=
        Finset.sum_congr rfl (fun i _ => mul_comm _ _)
      _ = _ := eq_sub_of_add_eq h
  have hsub : spanPart B x-d = spanPart B (x-d)-(d-spanPart B d) := by
    have he : spanPart B (x-d) = spanPart B x-spanPart B d := by
      funext i
      simp only [spanPart, rowMix, observeRows, rowRead_snd_sub, sub_mul,
        Finset.sum_sub_distrib, Pi.sub_apply]
    rw [he]
    funext i
    simp only [Pi.sub_apply]
    ring
  have hdiag : vectorEnergy (x-d) + vectorEnergy d ≤ vectorEnergy x := by
    simp only [vectorEnergy_eq, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    change (x i - leverage B i * x i)^2 + (leverage B i * x i)^2 ≤ x i ^ 2
    have hp := leverage_range ho i
    nlinarith only [mul_nonneg (mul_nonneg hp.1 (sub_nonneg.mpr hp.2)) (sq_nonneg (x i))]
  have hnonneg (z : I → ℝ) := vectorEnergy_nonneg z
  rw [hempty,hsub,row_energy_sub_of_orthogonal (hcross (x-d) d)]
  exact (add_le_add (by linarith only [hsplit (x-d), hnonneg (x-d-spanPart B (x-d))])
    (by linarith only [hsplit d, hnonneg (spanPart B d)])).trans hdiag

end
end V8.RealModel
