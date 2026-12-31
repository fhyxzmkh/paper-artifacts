import V8Math.BatchCharge
import V8Math.RoundLevels

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- All batches use the same array of n slots. Already observed slots
    are retained, fresh slots are chosen using only the previous answers.
    The conditions are pointwise also for a batch of length zero. -/
structure BatchPath (I : Type) [Fintype I] (n : ℕ) where
  rows : ℕ → (Fin n → ℝ) → Fin n → I → ℝ
  fresh : ℕ → (Fin n → ℝ) → Fin n → I → ℝ
  hist : ℕ → (I → ℝ) → Fin n → ℝ
  prev : ℕ → (Fin n → ℝ) → Fin n → ℝ
  before : ∀ j, BatchHistory (rows j) (fresh j) (hist j)
  prev_meas : ∀ j, Measurable (prev j)
  recover : ∀ j x, prev j (hist (j+1) x) = hist j x
  empty : ∀ x, rows 0 (hist 0 x) = 0
  step : ∀ j x k, rows (j+1) (hist (j+1) x) k =
    rows j (hist j x) k + fresh j (hist j x) k
  slot : ∀ j x k, rows j (hist j x) k = 0 ∨ fresh j (hist j x) k = 0


variable {I : Type} [Fintype I] {n : ℕ} {r s R : ℝ} {l j : ℕ} {f : ℝ → ℝ}

namespace BatchPath

def mean (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) (x : I → ℝ) :=
  batchMean (d.rows j) i r (d.hist j x)
def spent (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) (x : I → ℝ) :=
  batchAmount (d.rows j) i r (d.hist j x)
def extra (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) (x : I → ℝ) :=
  batchAmount (d.fresh j) i r (d.hist j x)

theorem combine (d : BatchPath I n) (j : ℕ) (x y : I → ℝ) :
    spanPart (d.rows (j+1) (d.hist (j+1) x)) y =
      spanPart (d.rows j (d.hist j x)) y + spanPart (d.fresh j (d.hist j x)) y := by
  funext i
  simp only [spanPart,rowMix,observeRows,Pi.add_apply,← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d.step]
  rcases d.slot j x k with h|h <;> simp [h]

theorem mean_span (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) (x : I → ℝ) :
    d.mean i r j x = r*spanPart (d.rows j (d.hist j x)) x i := by
  have h : observeRows (d.rows j (d.hist j x)) x = d.hist j x := congrFun (d.before j).record x
  rw [spanPart,h]
  rfl

theorem initial (d : BatchPath I n) (i : I) (r : ℝ) (x : I → ℝ) :
    d.mean i r 0 x = 0 ∧ d.spent i r 0 x = 0 := by
  simp [mean,spent,batchMean,batchAmount,d.empty,rowMix,leverage]

theorem mean_step (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) (x : I → ℝ) :
    d.mean i r (j+1) x = d.mean i r j x + batchGain (d.fresh j) i r (d.hist j x) x := by
  rw [d.mean_span,d.mean_span,d.combine,Pi.add_apply,mul_add]
  rfl

theorem spent_step (d : BatchPath I n) (i : I) (r : ℝ) (j : ℕ) (x : I → ℝ) :
    d.spent i r (j+1) x = d.spent i r j x + d.extra i r j x := by
  simp only [spent,extra,batchAmount,leverage,← mul_add,← Finset.sum_add_distrib]
  congr 1
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [d.step]
  rcases d.slot j x k with h|h <;> simp [h]

theorem spent_int (d : BatchPath I n) (i : I) (hr : r^2 < 1) (j : ℕ) :
    Integrable (d.spent i r j) (gaussianRows I) :=
  amount_integrable (d.before j).old_meas (d.before j).history_meas (d.before j).old i hr.le

theorem extra_int (d : BatchPath I n) (i : I) (hr : r^2 < 1) (j : ℕ) :
    Integrable (d.extra i r j) (gaussianRows I) :=
  amount_integrable (d.before j).new_meas (d.before j).history_meas (d.before j).current i hr.le

end BatchPath

end
end V8.RealModel
