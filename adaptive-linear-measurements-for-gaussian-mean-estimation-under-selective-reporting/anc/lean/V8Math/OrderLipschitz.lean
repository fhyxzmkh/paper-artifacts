import V8Math.OrderProduct

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

namespace Ranks
variable {n : ℕ}

/-- Decreasing functions after truncating their probability arguments. -/
structure LogLip (f : ℝ → ℝ) (K : ℝ) : Prop where
  nn : 0 ≤ K
  meas : Measurable f
  anti : ∀ {x y}, 0 < x → x ≤ y → f y ≤ f x
  diff : ∀ {x y}, 0 < x → x ≤ y → f x-f y ≤ K*(log y-log x)

def excess (f : ℝ → ℝ) (τ x : ℝ) := max (f x-f τ) 0
def entry (k : ℕ) (i : Fin n) : ℝ := if i.val < k then 1 else 0
def total (k : ℕ) (f : ℝ → ℝ) (y : Reports n) :=
  ∑ i, entry k i*f (order i y)
def average (k : ℕ) (f : ℝ → ℝ) (y : Reports n) := total k f y/k
def approx (k : ℕ) (f : ℝ → ℝ) (τ : ℝ) (y : Reports n) :=
  f τ+sampleSum (excess f τ) y/k

variable {k : ℕ} {τ K : ℝ} {f : ℝ → ℝ}

theorem total_eq (k : ℕ) (f : ℝ → ℝ) (y : Reports n) :
    total k f y = chosen (Iio k) f y := by simp [total,entry,chosen,ite_mul]

theorem Cut.entries (h : Cut n k τ) : (∑ i : Fin n, entry k i) = (k:ℝ) := by
  by_cases he : k = n
  · subst k
    simp [entry]
  let j : Fin n := ⟨k,lt_of_le_of_ne h.le he⟩
  have e : Finset.univ.filter (fun i : Fin n => i.val < k) = Finset.Iio j := by
    ext i
    simp [j,Fin.lt_def]
  rw [show (∑ i : Fin n, entry k i) = ∑ i : Fin n, if i.val < k then (1:ℝ) else 0 by rfl,
    Finset.sum_boole,e,Fin.card_Iio]

theorem LogLip.low (hf : LogLip f K) {x : ℝ} (hx : 0 < x) (hl : x ≤ τ) :
    excess f τ x = f x-f τ :=
  max_eq_left (sub_nonneg.mpr (hf.anti hx hl))

theorem LogLip.high (hf : LogLip f K) (ht : 0 < τ) {x : ℝ} (hh : τ ≤ x) :
    excess f τ x = 0 :=
  max_eq_right (sub_nonpos.mpr (hf.anti ht hh))

theorem LogLip.truncate (hf : LogLip f K) {x : ℝ} (hx : 0 < x) (ht : 0 < τ) :
    excess f τ x ≤ K*logExcess τ x := by
  rcases le_total x τ with h|h
  · rw [hf.low hx h,logExcess,indicator_of_mem (show x ∈ Ioc 0 τ from ⟨hx,h⟩)]
    exact hf.diff hx h
  rw [hf.high ht h]
  exact mul_nonneg hf.nn (logExcess_nn _ _)

end Ranks

end
end V8.RealModel
