import V8Math.OrthoBlock
import V8Math.AdaptiveRows

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

def gramSlots : {m : ℕ} → (Fin m → I → ℝ) → Fin m → I → ℝ
  | 0, _ => 0
  | m+1, B => Fin.snoc (gramSlots (pastRows B))
      (axisOf (residualMap (pastRows B) (B (Fin.last m))))

theorem gramSlots_old (B : Fin (n+1) → I → ℝ) (i : Fin n) :
    gramSlots B i.castSucc = gramSlots (pastRows B) i := by
  rw [gramSlots,Fin.snoc_castSucc]

theorem gramSlots_last (B : Fin (n+1) → I → ℝ) :
    gramSlots B (Fin.last n) = axisOf (residualMap (pastRows B) (B (Fin.last n))) := by
  rw [gramSlots,Fin.snoc_last]

theorem gramSlots_meas (n : ℕ) : Measurable (gramSlots (I := I) (m := n)) := by
  induction n with
  | zero =>
    rw [show gramSlots (I := I) (m := 0) = fun _ => 0 by funext B;rw [gramSlots]]
    exact measurable_const
  | succ n ih =>
    apply Measurable.of_eval
    intro j
    refine Fin.lastCases ?_ (fun i => ?_) j
    · simp only [gramSlots_last]
      exact axisOf_meas.comp ((residualMap_meas n).comp
        (pastRows_meas.prodMk (measurable_pi_apply _)))
    · simp only [gramSlots_old]
      exact (measurable_pi_apply i).comp (ih.comp pastRows_meas)

theorem gramSlots_zero (B : Fin n → I → ℝ) (i : Fin n) (h : B i = 0) : gramSlots B i = 0 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last =>
      rw [gramSlots_last,h]
      have hz : residualMap (pastRows B) 0 = 0 :=
        (residualMap_spec _).fix _ (fun j => by simp [rowRead])
      rw [hz,axisOf_zero]
    | cast i => rw [gramSlots_old];exact ih _ i h

theorem gramSlots_prefix {A B : Fin n → I → ℝ} (i : Fin n)
    (h : ∀ k ≤ i, A k = B k) : gramSlots A i = gramSlots B i := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.lastCases with
    | last => rw [show A=B from funext fun k => h k (Fin.le_last k)]
    | cast i =>
      rw [gramSlots_old,gramSlots_old]
      exact ih i (fun k hk => h k.castSucc (Fin.castSucc_le_castSucc_iff.mpr hk))

theorem gramSlots_silent (B : Fin n → I → ℝ) (x : I → ℝ) :
    SilentAt (gramSlots B) x ↔ SilentAt B x := by
  induction n with
  | zero => exact ⟨fun _ i => Fin.elim0 i,fun _ i => Fin.elim0 i⟩
  | succ n ih =>
    have hr := residualMap_spec (pastRows B)
    constructor
    · intro h
      have hx : SilentAt (pastRows B) x := (ih _).mp fun i => by
        rw [← gramSlots_old];exact h _
      intro i
      refine Fin.lastCases ?_ (fun j => hx j) i
      have he := h (Fin.last n)
      rw [gramSlots_last] at he
      rw [← hr.fix x hx,← hr.symmetric]
      conv_lhs => arg 1;rw [← axisOf_recover (residualMap _ _)]
      rw [rowRead_scale,he,mul_zero]
    · intro h
      have hx : SilentAt (pastRows B) x := fun i => h i.castSucc
      intro i
      refine Fin.lastCases ?_ (fun j => ?_) i
      · rw [gramSlots_last,axisOf,rowRead_scale,hr.symmetric,hr.fix _ hx,h,mul_zero]
      · rw [gramSlots_old]
        exact (ih _).mpr hx j

theorem gramSlots_residual (B : Fin n → I → ℝ) :
    residualMap (gramSlots B) = residualMap B := by
  have h := residualMap_spec B
  exact (residualMap_spec (gramSlots B)).unique ⟨h.symmetric,
    fun x => (gramSlots_silent B _).mpr (h.silent x),
    fun x hx => h.fix _ ((gramSlots_silent B x).mp hx)⟩

end
end V8.RealModel
