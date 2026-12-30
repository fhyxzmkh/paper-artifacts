import Paper.SmoothingApplication

set_option autoImplicit false

namespace Paper

open scoped BigOperators

variable {T n : ℕ}

/-- One row replaced in an independent product changes the full mask law by exactly
the one-row total variation. -/
theorem TV_update_independentMask (p q : MaskLaw T) (i : Fin n) (r : Fin n → MaskLaw T) :
    TV (fun u : Matrix n T => ∏ j, ((Function.update r i q) j).weight (u j))
      (fun u : Matrix n T => ∏ j, ((Function.update r i p) j).weight (u j)) =
      TV q.weight p.weight := by
  classical
  cases n with
  | zero => exact Fin.elim0 i
  | succ m =>
    let e := Fin.insertNthEquiv (fun _ : Fin (m+1) => Row T) i
    have hprod (v : Matrix (m+1) T) (w : MaskLaw T) :
        (∏ j, ((Function.update r i w) j).weight (v j)) =
          w.weight (v i) * ∏ j : Fin m, (r (i.succAbove j)).weight (v (i.succAbove j)) := by
      rw [Fin.prod_univ_succAbove _ i, Function.update_self]
      refine congrArg (_ * ·) (Finset.prod_congr rfl (fun j _ => ?_))
      rw [Function.update_of_ne (Fin.succAbove_ne _ _)]
    have habs (u : Row T) (v : Fin m → Row T) :
        |(∏ j, ((Function.update r i q) j).weight (e (u,v) j)) -
            (∏ j, ((Function.update r i p) j).weight (e (u,v) j))| =
          |q.weight u - p.weight u| * ∏ j, (r (i.succAbove j)).weight (v j) := by
      rw [hprod, hprod, ← sub_mul, abs_mul, abs_of_nonneg
        (Finset.prod_nonneg (fun j _ => (r (i.succAbove j)).nonneg _))]
      simp [e, Fin.insertNthEquiv]
    have hm : ∑ v : Fin m → Row T, ∏ j, (r (i.succAbove j)).weight (v j) = 1 := by
      rw [← Fintype.prod_sum]
      simp only [MaskLaw.mass, Finset.prod_const_one]
    unfold TV
    congr 1
    calc
      _ = ∑ uv : Row T × (Fin m → Row T), |q.weight uv.1 - p.weight uv.1| *
          ∏ j, (r (i.succAbove j)).weight (uv.2 j) :=
        (Fintype.sum_equiv e.symm _ _ (fun v => by
          obtain ⟨u, hu⟩ := e.surjective v
          rw [← hu, Equiv.symm_apply_apply]
          exact habs u.1 u.2))
      _ = _ := by rw [Fintype.sum_prod_type]; simp only [← Finset.mul_sum, hm, mul_one]

theorem TV_independentMaskTranscript_update_le (q p : MaskLaw T) (a : FeedbackRule n T)
    (i : Fin n) (r : Fin n → MaskLaw T) :
    TV (independentMaskTranscriptMass (Function.update r i q) a)
      (independentMaskTranscriptMass (Function.update r i p) a) ≤ TV q.weight p.weight :=
  (TV_pushMass_le (transcript a) _ _).trans_eq (TV_update_independentMask p q i r)

theorem transcriptMass_TV_le_rowTV (q p : MaskLaw T) (a : FeedbackRule n T) :
    TV (transcriptMass q a) (transcriptMass p a) ≤ (n : ℝ)*TV q.weight p.weight :=
  transcriptMass_le_of_one_row q p a (fun i r _ => TV_independentMaskTranscript_update_le q p a i r)

theorem Dfb_le_rowTV (q p : MaskLaw T) (hq : ∀ y, 0 < q.weight y) (hp : Dfb p n = 0) :
    Dfb q n ≤ 2*((n : ℝ)*TV q.weight p.weight) :=
  Dfb_le_two_comparisons q p hq hp (transcriptMass_TV_le_rowTV q p)

/-- Renormalizing a nonnegative density can add at most the original L¹ error. -/
theorem TV_normalized_le_L1 {α : Type*} [Fintype α] (p a : α → ℝ)
    (hp : ∑ u, p u = 1) (ha : ∀ u, 0 ≤ a u) (hm : 0 < ∑ u, a u) :
    TV (fun u => a u / ∑ v, a v) p ≤ ∑ u, |a u - p u| := by
  let m := ∑ u, a u
  have habs (u : α) : |a u / m - a u| = a u * |m⁻¹-1| := by
    rw [show a u / m - a u = a u * (m⁻¹-1) by rw [div_eq_mul_inv, mul_sub, mul_one],
      abs_mul, abs_of_nonneg (ha u)]
  have he : TV (fun u => a u / m) a = |1-m|/2 := by
    unfold TV
    rw [show (∑ u, |a u / m - a u|) = |1-m| from by
      simp only [habs, ← Finset.sum_mul]
      change m * |m⁻¹-1| = _
      calc
        _ = |m * (m⁻¹-1)| := by rw [abs_mul, abs_of_nonneg (show 0 ≤ m from hm.le)]
        _ = _ := by rw [mul_sub, mul_inv_cancel₀ (show m ≠ 0 from hm.ne'), mul_one]]
  have hmean : |1-m| ≤ ∑ u, |a u - p u| := by
    have h := Finset.abs_sum_le_sum_abs (s := (Finset.univ : Finset α)) (f := fun u => a u-p u)
    rw [Finset.sum_sub_distrib, hp] at h
    simpa only [abs_sub_comm 1 m] using h
  calc
    _ ≤ TV (fun u => a u / m) a + TV a p := TV_triangle _ _ _
    _ ≤ _ := by rw [he]; unfold TV; linarith

end Paper

