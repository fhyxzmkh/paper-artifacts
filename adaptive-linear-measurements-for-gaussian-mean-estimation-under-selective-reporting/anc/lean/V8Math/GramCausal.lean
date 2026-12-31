import V8Math.GramSlots

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

theorem gramSlots_block (B : Fin n → I → ℝ) : OrthoBlock (gramSlots B) := by
  induction n with
  | zero => exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  | succ n ih =>
    have h := ih (pastRows B)
    have hp (i : Fin n) : rowRead (gramSlots B i.castSucc) (gramSlots B (Fin.last n)) = 0 := by
      rw [gramSlots_old,gramSlots_last]
      have ht := residualMap_spec (pastRows B)
      exact (gramSlots_silent (pastRows B) _).mpr
        (show SilentAt (pastRows B) (axisOf (residualMap (pastRows B) (B (Fin.last n)))) from by
          rw [← ht.axis (B (Fin.last n))]
          exact ht.silent _) i
    constructor
    · intro j
      refine Fin.lastCases ?_ (fun i => ?_) j
      · rw [gramSlots_last]
        by_cases he : residualMap (pastRows B) (B (Fin.last n)) = 0
        · exact Or.inl (by rw [he,axisOf_zero])
        · exact Or.inr (axisOf_unit he)
      · rw [gramSlots_old]
        exact h.row i
    · intro i j hij
      cases i using Fin.lastCases <;> cases j using Fin.lastCases
      · exact (hij rfl).elim
      · rw [rowRead_symm];exact hp _
      · exact hp _
      · rw [gramSlots_old,gramSlots_old]
        exact h.perp _ _ (fun he => hij (congrArg Fin.castSucc he))

theorem sameAnswers_silent (B : Fin n → I → ℝ) (x y : I → ℝ) :
    SameAnswers B x y ↔ SilentAt B (y-x) := by
  simp only [SameAnswers,SilentAt,rowRead_snd_sub,sub_eq_zero]

theorem gramSlots_answers (B : Fin n → I → ℝ) (x y : I → ℝ) :
    SameAnswers (gramSlots B) x y ↔ SameAnswers B x y := by
  rw [sameAnswers_silent,gramSlots_silent,sameAnswers_silent]

theorem gramSlots_initial (B : Fin n → I → ℝ) (i : Fin n) (x y : I → ℝ)
    (h : ∀ k < i, rowRead (gramSlots B k) y = rowRead (gramSlots B k) x) :
    ∀ k < i, rowRead (B k) y = rowRead (B k) x := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last =>
      have he : SameAnswers (gramSlots (pastRows B)) x y := by
        intro k
        rw [← gramSlots_old]
        exact h _ (Fin.castSucc_lt_last k)
      intro j hj
      obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last hj.ne
      exact (gramSlots_answers _ _ _).mp he k
    | cast i =>
      have he := ih (pastRows B) i (fun k hk => by
        rw [← gramSlots_old]
        exact h _ (Fin.castSucc_lt_castSucc_iff.mpr hk))
      intro j hj
      obtain ⟨k,rfl⟩ := Fin.eq_castSucc_of_ne_last (hj.trans (Fin.castSucc_lt_last i)).ne
      exact he k (Fin.castSucc_lt_castSucc_iff.mp hj)

theorem AdaptiveRows.gram {B : (I → ℝ) → Fin n → I → ℝ} (h : AdaptiveRows B) :
    AdaptiveRows (gramSlots ∘ B) := by
  refine ⟨(gramSlots_meas n).comp h.meas,?_⟩
  intro x y i he
  have hh := gramSlots_initial (B x) i x y he
  exact gramSlots_prefix i fun k hk => h.past x y k fun j hj => hh j (hj.trans_le hk)

end
end V8.RealModel
