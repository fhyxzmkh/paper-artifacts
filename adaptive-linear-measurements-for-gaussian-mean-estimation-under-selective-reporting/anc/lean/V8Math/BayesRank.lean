import V8Math.FixedPairRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {I : Type} [Fintype I] {n m : ℕ} {B : Fin n → I → ℝ}
    {P Q : Measure ℝ} {u ε η : ℝ} {v : NNReal}

theorem fixed_rank_risk [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (hv : 0 < v) (hη : 0 ≤ η)
    (hp : klDiv P (gaussianReal 0 v) ≤ ENNReal.ofReal η) (hz : (∫ x, x ∂P) = 0)
    (hq : klDiv Q (gaussianReal 0 v) ≤ ENNReal.ofReal η) (hw : (∫ x, x ∂Q) = 0)
    (A : Fin m → I → ℝ) {δ : (Fin m → ℝ) → ℝ} (md : Measurable δ)
    (bd : ∀ y, δ y ∈ Icc (-1:ℝ) 1) (u : ℝ) :
    u^2*(1-2*m*η) ≤
      (squareRisk P u (fixedOutput A δ)+squareRisk Q (-u) (fixedOutput A δ))/2 := by
  obtain ⟨k,hk,C,ho,he⟩ := exists_ortho_rows A
  rw [Fintype.card_fin] at hk
  obtain ⟨ψ,mp,bp,hψ⟩ := fixedOutput_transfer he md bd
  have hb : UniformBound ψ := ⟨1,zero_le_one,fun x => abs_le.mpr (bp x)⟩
  rw [hψ]
  refine le_trans ?_ (ortho_rank_risk hv ho hη hp hz hq hw mp hb u)
  have hh : (k:ℝ) ≤ m := by exact_mod_cast hk
  exact mul_le_mul_of_nonneg_left (by linarith [mul_le_mul_of_nonneg_right hh hη]) (sq_nonneg _)

/-- Equation (bayesrank) including the infimum over independently randomized
    designs, signed rows, redundant rows and arbitrary measurable decoders. -/
theorem bayesrank (N m : ℕ) (hv : 0 < v) (hη : 0 ≤ η) (hu : u ∈ Icc (-1:ℝ) 1)
    (hp : InBand u ε P) (hz : (∫ x, x ∂P) = 0)
    (hk : klDiv P (gaussianReal 0 v) ≤ ENNReal.ofReal η) :
    u^2*(1-2*m*η) ≤ fixedMinimax N m ε := by
  let _ := hp.1
  let _ := hp.reflect.1
  apply fixed_pair_lower hu hp hp.reflect
  intro A δ md bd
  exact fixed_rank_risk hv hη hk hz ((reflect_KL v).trans hk) (reflect_center hz) A md bd u

end
end V8.RealModel
