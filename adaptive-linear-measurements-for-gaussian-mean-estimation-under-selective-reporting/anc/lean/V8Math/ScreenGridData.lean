import V8Math.ScreenMarkedGridRisk
import V8Math.ScreenGridFastMoments
import V8Math.ScreenGridCheckedList
import V8Math.ScreenGridChunks
import Mathlib.Data.List.Pairwise

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 1450000
namespace V8.RealModel.ScreenGrid

theorem fastRoundedRows_eq {rows : List CellEndpoint} (n k start : ℕ) :
    fastRoundedRows n k start rows =
      roundedGridRows n k start (fun i : Fin rows.length => rows.get i) := by
  induction rows generalizing start with
  | nil => rfl
  | cons x xs ih =>
    rw [fastRoundedRows,roundedGridRows_succ,fastRoundedGridCell_eq,ih]
    simp only [List.get_cons_zero,List.get_cons_succ']

def beforeEndpoint (prev next : CellEndpoint) : Prop := next.lower ≤ prev.lower ∧ next.upper ≤ prev.upper

theorem beforeEndpoint_trans {a b c : CellEndpoint} (h₁ : beforeEndpoint a b) (h₂ : beforeEndpoint b c) :
    beforeEndpoint a c := ⟨h₂.1.trans h₁.1,h₂.2.trans h₁.2⟩

def checkEndpointMeta (maxPenalty : ℕ) : CellEndpoint → ℕ → List CellEndpoint → Bool
  | _, _, [] => true
  | prev, i, row::rows =>
    decide (row.lower ≤ prev.lower) && decide (row.upper ≤ prev.upper) &&
    decide (row.lower < 8000000) && decide (widthPenaltyNumerator row i ≤ maxPenalty) &&
    checkEndpointMeta maxPenalty row (i+1) rows

theorem checkEndpointMeta_sound {maxPenalty i : ℕ} {prev : CellEndpoint} {rows : List CellEndpoint}
    (h : checkEndpointMeta maxPenalty prev i rows = true) :
    (prev::rows).Pairwise beforeEndpoint ∧
      ∀ j : Fin rows.length, (rows.get j).lower < 8000000 ∧
        widthPenaltyNumerator (rows.get j) (i+j.val) ≤ maxPenalty := by
  induction rows generalizing prev i with
  | nil => exact ⟨by simp,fun j => j.elim0⟩
  | cons row rows ih =>
    have h' : row.lower ≤ prev.lower ∧ row.upper ≤ prev.upper ∧ row.lower < 8000000 ∧
        widthPenaltyNumerator row i ≤ maxPenalty ∧ checkEndpointMeta maxPenalty row (i+1) rows = true := by
      simpa only [checkEndpointMeta,Bool.and_eq_true,decide_eq_true_eq,and_assoc] using h
    obtain ⟨hSort,hEach⟩ := ih h'.2.2.2.2
    obtain ⟨hAll,_⟩ := List.pairwise_cons.mp hSort
    refine ⟨List.pairwise_cons.mpr ⟨?_,hSort⟩,?_⟩
    · intro x hx
      rw [List.mem_cons] at hx
      rcases hx with rfl|hx
      · exact ⟨h'.1,h'.2.1⟩
      · exact beforeEndpoint_trans ⟨h'.1,h'.2.1⟩ (hAll x hx)
    · intro j
      refine Fin.cases ?_ (fun a => ?_) j
      · simpa only [List.get_cons_zero,Fin.val_zero,Nat.add_zero] using ⟨h'.2.2.1,h'.2.2.2.1⟩
      · simpa only [List.get_cons_succ',Fin.val_succ,← Nat.add_assoc,Nat.add_right_comm i] using hEach a

def lastEndpoint : CellEndpoint → List CellEndpoint → CellEndpoint
  | prev, [] => prev
  | _, x::xs => lastEndpoint x xs

theorem lastEndpoint_append (a b : List CellEndpoint) (prev : CellEndpoint) :
    lastEndpoint prev (a++b) = lastEndpoint (lastEndpoint prev a) b := by
  induction a generalizing prev with
  | nil => rfl
  | cons x a ih => exact ih x

theorem checkEndpointMeta_append {m i : ℕ} {p : CellEndpoint} {a b : List CellEndpoint}
    (ha : checkEndpointMeta m p i a = true)
    (hb : checkEndpointMeta m (lastEndpoint p a) (i+a.length) b = true) :
    checkEndpointMeta m p i (a++b) = true := by
  induction a generalizing p i with
  | nil => simpa only [List.nil_append,lastEndpoint,List.length_nil,Nat.add_zero] using hb
  | cons x a ih =>
    simp only [List.cons_append,checkEndpointMeta,Bool.and_eq_true] at ha ⊢
    refine ⟨⟨⟨⟨ha.1.1.1.1,ha.1.1.1.2⟩,ha.1.1.2⟩,ha.1.2⟩,ih ha.2 ?_⟩
    simpa only [lastEndpoint,List.length_cons,← Nat.add_assoc,Nat.add_right_comm i] using hb

theorem endpoint_meta_antitone {m i : ℕ} {p : CellEndpoint} {rows : List CellEndpoint}
    (h : checkEndpointMeta m p i rows = true) :
    Antitone (fun j : Fin rows.length => (rows.get j).lower) ∧
      Antitone (fun j : Fin rows.length => (rows.get j).upper) := by
  have hPair := (List.pairwise_cons.mp (checkEndpointMeta_sound h).1).2
  have hAnti : ∀ a b : Fin rows.length, a ≤ b → beforeEndpoint (rows.get a) (rows.get b) := by
    intro a b hab
    obtain rfl|hab := eq_or_lt_of_le hab
    · exact ⟨le_rfl,le_rfl⟩
    · exact List.pairwise_iff_get.mp hPair a b hab
  exact ⟨fun a b h => (hAnti a b h).1,fun a b h => (hAnti a b h).2⟩

end V8.RealModel.ScreenGrid