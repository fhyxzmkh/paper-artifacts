import V8Math.BatchPath

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {r s R : ℝ} {l j : ℕ} {f : ℝ → ℝ}

namespace BatchPath

def charge (d : BatchPath I n) (i : I) (r R : ℝ) (l : ℕ) : ℕ → (Fin n → ℝ) → ℝ
  | 0 => fun _ => 0
  | j+1 => fun a => nextCharge R (roundLevel l R (j+1)) (charge d i r R l j (d.prev j a))
      (batchMean (d.rows (j+1)) i r a) (batchAmount (d.rows (j+1)) i r a)

def meter (d : BatchPath I n) (i : I) (r R : ℝ) (l j : ℕ) (x : I → ℝ) :=
  d.charge i r R l j (d.hist j x)

theorem charge_meas (d : BatchPath I n) (i : I) (r R : ℝ) (l j : ℕ) :
    Measurable (d.charge i r R l j) := by
  induction j with
  | zero => rw [charge];exact measurable_const
  | succ j ih =>
    rw [charge]
    exact nextCharge_meas _ _ (ih.comp (d.prev_meas _))
      (batchMean_meas (d.before _).old_meas _ _) (batchAmount_meas (d.before _).old_meas _ _)

theorem meter_meas (d : BatchPath I n) (i : I) (r R : ℝ) (l j : ℕ) :
    Measurable (d.meter i r R l j) :=
  (d.charge_meas i r R l j).comp (d.before j).history_meas

theorem meter_eq (d : BatchPath I n) (i : I) (r R : ℝ) (l j : ℕ) (x : I → ℝ) :
    d.meter i r R l (j+1) x = nextCharge R (roundLevel l R (j+1)) (d.meter i r R l j x)
      (d.mean i r (j+1) x) (d.spent i r (j+1) x) := by
  unfold meter
  simp only [charge,d.recover]
  rfl

theorem meter_range (d : BatchPath I n) (i : I) (r : ℝ) (hR : 2 ≤ R) (l j : ℕ) (x : I → ℝ) :
    d.meter i r R l j x ∈ Icc (0:ℝ) 1 := by
  cases j with
  | zero => exact ⟨le_rfl,zero_le_one⟩
  | succ j =>
    rw [d.meter_eq]
    exact nextCharge_range _ _ _ (zero_le_one.trans (roundLevel_one hR l j))
      (amount_nonneg _ _ _ _)

theorem ready (d : BatchPath I n) (i : I) (r : ℝ) (hR : 2 ≤ R) (hj : j ≤ l) (x : I → ℝ) :
    Ready R (roundLevel l R j) (roundLevel l R (j+1)) (d.meter i r R l j x)
      (d.mean i r j x) (d.spent i r j x) := by
  cases j with
  | zero => rw [(d.initial i r x).1,(d.initial i r x).2];exact initial_ready hR _
  | succ j =>
    obtain ⟨h₁,h₂⟩ := roundLevel_small hR (show j < l from hj)
    rw [d.meter_eq]
    exact nextCharge_ready hR (zero_lt_one.trans_le (roundLevel_one hR l j))
      (roundLevel_mono hR l (Nat.le_succ _)) h₁ h₂ (amount_nonneg _ _ _ _) _ _

theorem survive_last (d : BatchPath I n) (i : I) (r : ℝ) (hR : 2 ≤ R) (x : I → ℝ)
    (h : d.meter i r R l l x < 1) :
    Survives R (roundLevel l R l) (d.mean i r l x) (d.spent i r l x) :=
  ((d.ready i r hR le_rfl x).2 h).1

theorem meter_frozen (d : BatchPath I n) (i : I) (r R : ℝ) (l j : ℕ) (x : I → ℝ)
    (h : d.meter i r R l j x = 1) : d.meter i r R l (j+1) x = 1 := by
  rw [d.meter_eq,nextCharge,ite_eq_left h]

theorem meter_marked (d : BatchPath I n) (i : I) (r : ℝ) (hR : 2 ≤ R) (l : ℕ) (x : I → ℝ)
    (h : ∃ j < l, roundLevel l R (j+1)/R^2 < d.spent i r (j+1) x ∨
      roundLevel l R (j+1)/(32*R) < |d.mean i r (j+1) x|) :
    d.meter i r R l l x = 1 := by
  obtain ⟨j,hj,he⟩ := h
  have hp := zero_lt_one.trans_le (roundLevel_one hR l j)
  have hb : 0 < R := by linarith
  have hm : d.meter i r R l (j+1) x = 1 := by
    rw [d.meter_eq]
    rcases he with hv|hu
    · exact variance_mark hb hp hv _ _
    · exact mean_mark hb hp (amount_nonneg _ _ _ _) hu _
  have hs (k : ℕ) (hk : j+1 ≤ k) : d.meter i r R l k x = 1 := by
    induction k,hk using Nat.le_induction with
    | base => exact hm
    | succ k _ ih => exact d.meter_frozen i r R l k x ih
  exact hs l hj

end BatchPath

end
end V8.RealModel
