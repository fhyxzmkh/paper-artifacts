import V8Math.SequentialResidual

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

def SameAnswers (B : Fin n → I → ℝ) (x y : I → ℝ) :=
  ∀ j, rowRead (B j) y = rowRead (B j) x

/-- Fix the independent seed. Rows are the actual rows evaluated along a path.
    No rank or nonzero-row hypothesis is required. -/
structure AdaptiveRows (B : (I → ℝ) → Fin n → I → ℝ) : Prop where
  meas : Measurable B
  past : ∀ (x y : I → ℝ) (j : Fin n),
    (∀ k < j, rowRead (B x k) y = rowRead (B x k) x) → B y j = B x j

def refreshPath (B : (I → ℝ) → Fin n → I → ℝ) (p : (I → ℝ) × (I → ℝ)) :=
  redraw (B p.1) p.1 p.2

theorem AdaptiveRows.agree {B : (I → ℝ) → Fin n → I → ℝ} (h : AdaptiveRows B)
    {x y : I → ℝ} (he : SameAnswers (B x) x y) : B y = B x := by
  funext j
  exact h.past x y j (fun k _ => he k)

theorem AdaptiveRows.cut {B : (I → ℝ) → Fin (n+1) → I → ℝ} (h : AdaptiveRows B) :
    AdaptiveRows (fun x => pastRows (B x)) := by
  refine ⟨pastRows_meas.comp h.meas,?_⟩
  intro x y j he
  apply h.past x y j.castSucc
  intro k hk
  obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hk.trans_le (Fin.le_last _)))
  exact he k (Fin.castSucc_lt_castSucc_iff.mp hk)

theorem AdaptiveRows.last_agree {B : (I → ℝ) → Fin (n+1) → I → ℝ} (h : AdaptiveRows B)
    {x y : I → ℝ} (he : SameAnswers (pastRows (B x)) x y) : B y = B x := by
  funext j
  apply h.past x y j
  intro k hk
  obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last (ne_of_lt (hk.trans_le (Fin.le_last _)))
  exact he k

theorem AdaptiveRows.refresh_meas {B : (I → ℝ) → Fin n → I → ℝ} (h : AdaptiveRows B) :
    Measurable (refreshPath B) :=
  redraw_meas.comp ((h.meas.comp measurable_fst).prodMk measurable_id)

theorem AdaptiveRows.refresh_agree {B : (I → ℝ) → Fin n → I → ℝ} (h : AdaptiveRows B)
    (x y : I → ℝ) : B (refreshPath B (x,y)) = B x :=
  h.agree (redraw_answers _ _ _)

end
end V8.RealModel
