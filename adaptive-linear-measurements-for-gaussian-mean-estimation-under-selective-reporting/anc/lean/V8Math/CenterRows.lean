import V8Math.GaussianRemainder
import V8Math.FixedBasis
import V8Math.RotationTrace
import V8Math.AxisRefresh

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I K J : Type} [Fintype I] [Fintype K] [Fintype J]

def centerRows (τ : ℝ) (A : K → I → ℝ) (j : K) : Option I → ℝ :=
  appendReal (A j) (τ*∑ i, A j i)

def centerProbe (I : Type) (τ : ℝ) : Option I → ℝ := appendReal (fun _ => -τ) 1

def CenterSpace (τ : ℝ) (B : J → Option I → ℝ) :=
  ∀ j, rowRead (B j) (centerProbe I τ) = 0

def centerObserve (τ : ℝ) (p : (I → ℝ) × ℝ) (i : I) := p.1 i+τ*p.2

omit [Fintype K] in
theorem centerRows_read (τ : ℝ) (A : K → I → ℝ) (p : (I → ℝ) × ℝ) :
    projectRows (centerRows τ A) p = observeRows A (centerObserve τ p) := by
  funext j
  change rowRead (appendReal (A j) (τ*∑ i, A j i)) (appendReal p.1 p.2) = _
  rw [rowRead_append]
  simp only [observeRows,centerObserve,rowRead,mul_add,Finset.sum_add_distrib,← Finset.sum_mul]
  ring

omit [Fintype K] in
theorem centerRows_silent (τ : ℝ) (A : K → I → ℝ) (j : K) :
    rowRead (centerRows τ A j) (centerProbe I τ) = 0 := by
  rw [centerRows,centerProbe,rowRead_append]
  simp only [rowRead,← Finset.sum_mul]
  ring

theorem CenterSpace.of_span {τ : ℝ} {A : K → I → ℝ} {B : J → Option I → ℝ}
    (h : SameRowSpace (centerRows τ A) B) : CenterSpace τ B := by
  intro j
  have hm := row_mem_mix B j
  rw [← show Set.range (rowMix (centerRows τ A)) = Set.range (rowMix B) from h] at hm
  obtain ⟨w,hw⟩ := hm
  rw [← hw,rowRead_mix]
  simp_rw [centerRows_silent]
  simp [rowRead]

theorem centerProbe_norm (I : Type) [Fintype I] (τ : ℝ) :
    rowRead (centerProbe I τ) (centerProbe I τ) = 1+Fintype.card I*τ^2 := by
  rw [centerProbe,rowRead_append]
  simp [rowRead,sq]

variable {B : J → Option I → ℝ} {τ : ℝ}

theorem CenterSpace.residual (h : CenterSpace τ B) :
    rowRead (leftoverRow B none) (centerProbe I τ) = 1 := by
  rw [leftoverRow,rowRead_sub,rowRead_unit,rowRead_mix]
  have ht (j) := h j
  simp_rw [ht]
  change 1-rowRead _ _ = _
  simp [rowRead]

theorem CenterSpace.cost (h : CenterSpace τ B) (ho : OrthoRows B) :
    1 ≤ (1-leverage B none)*(1+Fintype.card I*τ^2) := by
  have hh := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (leftoverRow B none) (centerProbe I τ)
  rw [← centerProbe_norm,← leftover_norm ho]
  have hs : rowRead (leftoverRow B none) (centerProbe I τ)^2 ≤
      rowRead (leftoverRow B none) (leftoverRow B none)*
      rowRead (centerProbe I τ) (centerProbe I τ) := by simpa only [sq,rowRead] using hh
  rwa [h.residual,one_pow] at hs

theorem CenterSpace.available (h : CenterSpace τ B) (ho : OrthoRows B) :
    leverage B none < 1 := by
  by_contra! hb
  have hh := mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hb)
    (show 0 ≤ 1+Fintype.card I*τ^2 by positivity)
  linarith only [hh,h.cost ho]

end
end V8.RealModel
