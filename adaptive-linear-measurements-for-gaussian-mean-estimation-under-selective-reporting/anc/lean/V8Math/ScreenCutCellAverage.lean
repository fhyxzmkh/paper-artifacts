import V8Math.ScreenRoundFrozen
import V8Math.OrderCoupling

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 420000
namespace V8.RealModel.ScreenGrid
noncomputable section

open Ranks

theorem cutProfile_cell_update {a b t low high : ℝ}
    (_hab : a ≤ b) (ht : t ∈ Icc a b) {l h : ℝ → ℝ}
    (hL : ∀ x ∈ Ico a b, l x = low) (hH : ∀ x ∈ Ico a b, h x = high)
    (x : ℝ) :
    cutProfile t l h x = cutProfile a l h x+(high-low)*cellHit a t x := by
  by_cases hxa : x < a
  · simp [cutProfile,cellHit,hxa,hxa.trans_le ht.1,hxa.not_ge]
  by_cases hxt : x < t
  · have hmem : x ∈ Ico a b := ⟨le_of_not_gt hxa,hxt.trans_le ht.2⟩
    simp only [cutProfile,ite_eq_left hxt,ite_eq_right hxa,cellHit,
      ite_eq_left (show x ∈ Ico a t from ⟨le_of_not_gt hxa,hxt⟩),
      hL x hmem,hH x hmem,mul_one]
    ring
  · simp [cutProfile,cellHit,hxa,hxt]

theorem average_cellHit {n : ℕ} (k : ℕ) {a b : ℝ} (hab : a ≤ b) (u : Reports n) :
    average k (cellHit a b) u = cappedCellCount k a b u/k := by
  have h := gridProfile_average (ι := Unit) k (a := fun _ => a) (b := fun _ => b) (fun _ => hab)
    (fun _ => 1) u
  have he : gridProfile (fun _ : Unit => a) (fun _ => b) (fun _ => 1) = cellHit a b := by
    funext x
    simp [gridProfile,cellHit]
  rw [he] at h
  simpa only [Fintype.sum_unique,one_mul] using h

theorem average_cutProfile_cell_update {n : ℕ} (k : ℕ) {a b t low high : ℝ}
    (hab : a ≤ b) (ht : t ∈ Icc a b) {l h : ℝ → ℝ}
    (hL : ∀ x ∈ Ico a b, l x = low) (hH : ∀ x ∈ Ico a b, h x = high)
    (u : Reports n) :
    average k (cutProfile t l h) u = average k (cutProfile a l h) u+
      ((high-low)/k)*cappedCellCount k a t u := by
  have he := funext (cutProfile_cell_update hab ht hL hH)
  rw [he,average_add,average_smul,average_cellHit k ht.1]
  ring

theorem antitone_average_insert_constant {n k : ℕ} (i : Fin (n+1)) (v : Reports n)
    {f : ℝ → ℝ} (hf : Antitone f) {a x : ℝ} (hx : f x = f a) :
    average k f (i.insertNth x v) = average k f (i.insertNth a v) := by
  let g (z : ℝ) := -f z
  have hg : Monotone g := fun _ _ h => neg_le_neg (hf h)
  have he : g ∘ i.insertNth x v = g ∘ i.insertNth a v := by
    funext j
    by_cases hj : j = i
    · subst j
      simp only [Function.comp_apply,Fin.insertNth_apply_same,g,hx]
    · obtain ⟨l,rfl⟩ := Fin.exists_succAbove_eq hj
      simp only [Function.comp_apply,Fin.insertNth_apply_succAbove]
  have e := congrArg (average k id) he
  have eX := average_monotone_map (k := k) (y := i.insertNth x v) (hg.monotoneOn univ) (fun _ => mem_univ _)
  have eA := average_monotone_map (k := k) (y := i.insertNth a v) (hg.monotoneOn univ) (fun _ => mem_univ _)
  rw [eX,eA] at e
  have hNeg : g = fun z => (-1:ℝ)*f z := by
    funext z
    simp [g]
  simp_rw [hNeg,average_smul] at e
  linarith only [e]

end
end V8.RealModel.ScreenGrid
