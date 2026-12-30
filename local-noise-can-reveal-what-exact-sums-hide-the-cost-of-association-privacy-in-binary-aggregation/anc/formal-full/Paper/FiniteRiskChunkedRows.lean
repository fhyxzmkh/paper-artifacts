import Paper.FiniteRiskRowEvaluator

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 1000000

namespace Paper.ScalarRisk

/-- Advances the count experiment recurrence without retaining the earlier rows. -/
def advanceCountRows (a b : ℕ) : ℕ → List ℕ → List ℕ
  | 0, row => row
  | l+1, row => advanceCountRows a b l (nextIntegralMassRow a b 0 0 row)

/-- Checks consecutive rows and discards each row after computing its check and successor. -/
def checkCountRows (a b : ℕ) (check : ℕ → List ℕ → Bool) : ℕ → ℕ → List ℕ → Bool
  | 0, _, _ => true
  | l+1, i, row => check i row && checkCountRows a b check l (i+1)
      (nextIntegralMassRow a b 0 0 row)

theorem nextIntegralMassRow_eq_at {n a b i : ℕ} (ha : 0 < a) (hi : i < n) :
    nextIntegralMassRow a b 0 0 (integralMassRow n a b ⟨i, by omega⟩) =
      integralMassRow n a b ⟨i+1, by omega⟩ := by
  change nextIntegralMassRow a b 0 0 (integralMassRow n a b (⟨i,hi⟩ : Fin n).castSucc) =
    integralMassRow n a b (⟨i,hi⟩ : Fin n).succ
  exact generate_next_row ha _

theorem advanceCountRows_eq {n a b : ℕ} (ha : 0 < a) (i l : ℕ) (hil : i+l ≤ n) :
    advanceCountRows a b l (integralMassRow n a b ⟨i, by omega⟩) =
      integralMassRow n a b ⟨i+l, by omega⟩ := by
  induction l generalizing i with
  | zero => rfl
  | succ l ih =>
    rw [advanceCountRows, nextIntegralMassRow_eq_at ha (by omega)]
    exact (ih (i+1) (by omega)).trans (congrArg (integralMassRow n a b) (Fin.ext (by simp; omega)))

theorem checkCountRows_sound {n a b : ℕ} (ha : 0 < a) (check : ℕ → List ℕ → Bool)
    (i l : ℕ) (hi : i ≤ n) (hil : i+l ≤ n+1)
    (hc : checkCountRows a b check l i (integralMassRow n a b ⟨i, by omega⟩) = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    check r.val (integralMassRow n a b r) = true := by
  induction l generalizing i with
  | zero => omega
  | succ l ih =>
    rw [checkCountRows, Bool.and_eq_true] at hc
    by_cases he : r.val = i
    · have hR : r = ⟨i, by omega⟩ := Fin.ext he
      rw [hR]
      exact hc.1
    · have hi' : i < n := by have := r.isLt; omega
      have hnext := hc.2
      rw [nextIntegralMassRow_eq_at ha hi'] at hnext
      exact ih (i+1) (by omega) (by omega) hnext (by omega) (by omega)

def rowUpperCheck (n s den hi : ℕ) (bound : ℤ) (grid : List ℕ) (i : ℕ) (row : List ℕ) : Bool :=
  decide (endpointRiskRow n s i grid row * den ≤ (hi : ℤ) * bound)

def endpointUpperChunk (n a b s den hi i l : ℕ) : Bool :=
  let grid := roundedEndpointList n a b s
  let bound := (((a+b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2)
  checkCountRows a b (rowUpperCheck n s den hi bound grid) l i
    (advanceCountRows a b i (binomialList n b a))

theorem integralEndpointRisk_upper_of_chunk {n a b s den hi i l : ℕ} (ha : 0 < a)
    (hi₀ : i ≤ n) (hil : i+l ≤ n+1) (h : endpointUpperChunk n a b s den hi i l = true)
    (r : Fin (n+1)) (hr₁ : i ≤ r.val) (hr₂ : r.val < i+l) :
    integralEndpointRisk n a b s r * den ≤ (hi : ℤ) * (((a + b : ℕ) : ℤ)^n * ((n : ℤ)*s)^2) := by
  unfold endpointUpperChunk at h
  have hSeed : advanceCountRows a b i (binomialList n b a) =
      integralMassRow n a b ⟨i, by omega⟩ := by
    rw [binomialList_initial]
    have hzero : (0 : Fin (n+1)) = ⟨0,Nat.succ_pos n⟩ := Fin.ext (Fin.val_zero (n+1))
    rw [hzero]
    exact (advanceCountRows_eq (b := b) ha 0 i (by simpa using hi₀)).trans
      (congrArg (integralMassRow n a b) (Fin.ext (Nat.zero_add _)))
  rw [hSeed] at h
  have hc := checkCountRows_sound (n := n) ha _ i l hi₀ hil h r hr₁ hr₂
  unfold rowUpperCheck at hc
  rw [endpointRiskRow_eq] at hc
  exact of_decide_eq_true hc

end Paper.ScalarRisk






