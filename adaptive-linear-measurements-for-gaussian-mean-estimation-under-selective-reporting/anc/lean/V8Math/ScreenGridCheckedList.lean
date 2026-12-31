import V8Math.ScreenGridCellsBy
import Mathlib.Data.List.TakeDrop

set_option autoImplicit false
set_option maxHeartbeats 1250000
namespace V8.RealModel.ScreenGrid
open QuadCheck

def CellEndpoint.checkBy (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c i : ℕ) (row : CellEndpoint) : Bool :=
  decide (2000000 ≤ row.lower) && decide (row.lower ≤ row.upper) && decide (row.upper ≤ 8000000) &&
    decide (c ≤ row.lower) &&
    decide (cellMassNumerator (i+1)*(S*gainScale) ≤
      pairSurvivalLowerBy tail nodes row.lower c*cellMassDenominator n) &&
    (if i=0 then decide (row.upper=8000000) else
      decide (3*cap*(tail row.upper).hi*cellMassDenominator n ≤ cellMassNumerator i*r*S))

theorem CellEndpoint.checkBy_eq_true {tail : ℤ → Box} {nodes : ℕ → ℕ}
    {n r cap c i : ℕ} {row : CellEndpoint} :
    row.checkBy tail nodes n r cap c i = true ↔ row.CertifiedBy tail nodes n r cap c i := by
  by_cases hi : i=0 <;> simp [CellEndpoint.checkBy,CellEndpoint.CertifiedBy,hi,and_assoc]

def checkCells (tail : ℤ → Box) (nodes : ℕ → ℕ)
    (n r cap c : ℕ) : ℕ → List CellEndpoint → Bool
  | _, [] => true
  | i, row::rows => row.checkBy tail nodes n r cap c i && checkCells tail nodes n r cap c (i+1) rows

theorem checkCells_sound {tail : ℤ → Box} {nodes : ℕ → ℕ}
    {n r cap c i : ℕ} {rows : List CellEndpoint}
    (h : checkCells tail nodes n r cap c i rows = true) (j : Fin rows.length) :
    (rows.get j).CertifiedBy tail nodes n r cap c (i+j.val) := by
  induction rows generalizing i with
  | nil => exact j.elim0
  | cons a rows ih =>
    have h' := Bool.and_eq_true_iff.mp h
    refine Fin.cases ?_ (fun l => ?_) j
    · simpa only [List.get_cons_zero,Fin.val_zero,Nat.add_zero] using
        CellEndpoint.checkBy_eq_true.mp h'.1
    · simpa only [List.get_cons_succ',Fin.val_succ,← Nat.add_assoc,Nat.add_right_comm i] using ih h'.2 l

theorem checkCells_append {tail : ℤ → Box} {nodes : ℕ → ℕ}
    {n r cap c i : ℕ} {a b : List CellEndpoint}
    (ha : checkCells tail nodes n r cap c i a = true)
    (hb : checkCells tail nodes n r cap c (i+a.length) b = true) :
    checkCells tail nodes n r cap c i (a++b) = true := by
  induction a generalizing i with
  | nil => simpa only [List.nil_append,List.length_nil,Nat.add_zero] using hb
  | cons x a ih =>
    simp only [checkCells,List.cons_append,Bool.and_eq_true] at ha ⊢
    refine ⟨ha.1,ih ha.2 ?_⟩
    simpa only [List.length_cons,← Nat.add_assoc,Nat.add_right_comm i] using hb

end V8.RealModel.ScreenGrid