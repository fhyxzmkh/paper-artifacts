import V8Math.ScreenGridSurvival

open Set
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace V8.RealModel
namespace ScreenGrid

structure CellEndpoint where
  lower : ℕ
  upper : ℕ
  deriving DecidableEq, Inhabited

def rowsPerGrid : ℕ := 16384

def cellMassNumerator (i : ℕ) : ℕ := 100*i^2

def cellMassDenominator (n : ℕ) : ℕ := n*rowsPerGrid^2

def CellEndpoint.Certified (n r cap c i : ℕ) (row : CellEndpoint) : Prop :=
  2000000 ≤ row.lower ∧ row.lower ≤ row.upper ∧ row.upper ≤ 8000000 ∧ c ≤ row.lower ∧
    cellMassNumerator (i+1)*(QuadCheck.S*gainScale) ≤
      pairSurvivalLower r cap row.lower c*cellMassDenominator n ∧
    (if i=0 then row.upper=8000000 else
      3*cap*(tailMicros row.upper).hi*cellMassDenominator n ≤ cellMassNumerator i*r*QuadCheck.S)

instance CellEndpoint.certifiedDecidable (n r cap c i : ℕ) (row : CellEndpoint) :
    Decidable (row.Certified n r cap c i) := by unfold CellEndpoint.Certified; infer_instance

theorem CellEndpoint.certified_lower {n r cap c i : ℕ} {row : CellEndpoint}
    (hr : 0 < r) (hn : 0 < n) (h : row.Certified n r cap c i) :
    (cellMassNumerator (i+1):ℝ)/cellMassDenominator n ≤ pairSurvivalExpr r cap row.lower c := by
  have hden : 0 < (cellMassDenominator n:ℝ) := by
    exact_mod_cast (show 0 < cellMassDenominator n from Nat.mul_pos hn (by decide))
  have hscale : 0 < (QuadCheck.S:ℝ)*gainScale := by
    exact mul_pos QuadCheck.grid_pos (by exact_mod_cast (show 0 < gainScale by decide))
  have hg (j : ℕ) (_ : j ∈ Finset.range 6) : 0 ≤ (row.lower:ℤ)+screenOffset j-c := by
    have hOff : 0 ≤ screenOffset j := by
      have he : Monotone screenOffset := monotone_nat_of_le_succ screenOffset_next
      exact he (Nat.zero_le _)
    have hC : (c:ℤ) ≤ row.lower := by exact_mod_cast h.2.2.2.1
    omega
  refine (_root_.le_trans ?_ (pairSurvivalLower_sound hr hg))
  apply (div_le_div_iff₀ hden hscale).2
  exact_mod_cast h.2.2.2.2.1

theorem CellEndpoint.certified_upper {n r cap c i : ℕ} {row : CellEndpoint}
    (hr : 0 < r) (hn : 0 < n) (hi : 0 < i) (h : row.Certified n r cap c i) :
    3*(cap:ℝ)/r*Q (micros row.upper) ≤ (cellMassNumerator i:ℝ)/cellMassDenominator n := by
  let q := (tailMicros row.upper).hi
  have hn' : 3*cap*q*(cellMassDenominator n:ℤ) ≤
      cellMassNumerator i*r*QuadCheck.S := by
    simpa only [ite_eq_right hi.ne'] using h.2.2.2.2.2
  have hq : Q (micros row.upper) ≤ (q:ℝ)/QuadCheck.S :=
    (le_div_iff₀ QuadCheck.grid_pos).2 (tailMicros_sound row.upper).2
  have hd : 0 < (cellMassDenominator n:ℝ) := by
    exact_mod_cast (show 0 < cellMassDenominator n from Nat.mul_pos hn (by decide))
  have hPos : 0 < (r:ℝ)*QuadCheck.S := mul_pos (by exact_mod_cast hr) QuadCheck.grid_pos
  have hR : 3*(cap:ℝ)*(q:ℝ)*(cellMassDenominator n:ℝ) ≤
      (cellMassNumerator i:ℝ)*r*QuadCheck.S := by
    exact_mod_cast hn'
  refine (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ 3*(cap:ℝ)/r)).trans ?_
  rw [div_mul_div_comm,div_le_div_iff₀ hPos hd,← mul_assoc]
  exact hR

end ScreenGrid
end V8.RealModel
