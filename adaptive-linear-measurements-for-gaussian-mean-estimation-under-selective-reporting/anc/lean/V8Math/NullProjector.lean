import V8Math.NormalizeAxis

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I]

def SilentAt (B : J → I → ℝ) (x : I → ℝ) := ∀ j, rowRead (B j) x = 0

structure NullProjector (B : J → I → ℝ) (R : (I → ℝ) → I → ℝ) : Prop where
  symmetric : ∀ x y, rowRead (R x) y = rowRead x (R y)
  silent : ∀ x, SilentAt B (R x)
  fix : ∀ x, SilentAt B x → R x = x

namespace NullProjector
variable {B : J → I → ℝ} {R : (I → ℝ) → I → ℝ}

theorem coord (h : NullProjector B R) (x : I → ℝ) (i : I) :
    R x i = rowRead (R (unitRow i)) x := by
  rw [h.symmetric,rowRead_unit]

theorem add (h : NullProjector B R) (x y : I → ℝ) : R (x+y) = R x+R y := by
  funext i
  rw [Pi.add_apply,h.coord,h.coord x,h.coord y,rowRead_snd_add]

theorem sub (h : NullProjector B R) (x y : I → ℝ) : R (x-y) = R x-R y := by
  funext i
  rw [Pi.sub_apply,h.coord,h.coord x,h.coord y,rowRead_snd_sub]

theorem scale (h : NullProjector B R) (s : ℝ) (x : I → ℝ) : R (s • x) = s • R x := by
  funext i
  rw [Pi.smul_apply,h.coord,h.coord x,rowRead_snd_scale,smul_eq_mul]

theorem idempotent (h : NullProjector B R) (x : I → ℝ) : R (R x) = R x :=
  h.fix _ (h.silent x)

theorem axis (h : NullProjector B R) (x : I → ℝ) :
    R (axisOf (R x)) = axisOf (R x) := by rw [axisOf,h.scale,h.idempotent]

theorem remove (h : NullProjector B R) (x y : I → ℝ) :
    R (removeAxis (axisOf (R x)) (R y)) = removeAxis (axisOf (R x)) (R y) := by
  rw [removeAxis,h.sub,h.scale,h.idempotent,h.axis]

theorem unique (h : NullProjector B R) {D : (I → ℝ) → I → ℝ} (hd : NullProjector B D) :
    R = D := by
  funext x i
  rw [h.coord,← hd.fix _ (h.silent _),hd.symmetric,h.symmetric,h.fix _ (hd.silent _),rowRead_unit]

end NullProjector

def pastRows {n : ℕ} (B : Fin (n+1) → I → ℝ) (j : Fin n) := B j.castSucc

theorem next_nullProjector {n : ℕ} {B : Fin (n+1) → I → ℝ} {R : (I → ℝ) → I → ℝ}
    (h : NullProjector (pastRows B) R) :
    NullProjector B (fun x => removeAxis (axisOf (R (B (Fin.last n)))) (R x)) := by
  let b := B (Fin.last n)
  let v := axisOf (R b)
  have hv : R v = v := h.axis b
  have he (x : I → ℝ) : rowRead v (R x) = rowRead v x := by
    rw [← h.symmetric,hv]
  constructor
  · intro x y
    change rowRead (removeAxis v (R x)) y = rowRead x (removeAxis v (R y))
    rw [removeAxis,removeAxis,rowRead_sub,rowRead_snd_sub,rowRead_scale,rowRead_snd_scale,
      h.symmetric,he,he,rowRead_symm x v]
    ring
  · intro x j
    have hu := h.remove b x
    refine Fin.lastCases ?_ (fun k => ?_) j
    · change rowRead b (removeAxis v (R x)) = 0
      rw [← hu,← h.symmetric]
      exact axisOf_perp _ _
    · rw [← hu]
      exact h.silent _ k
  · intro x hx
    have hx' : R x = x := h.fix _ (fun i => hx i.castSucc)
    have hz : rowRead (R b) x = 0 := by rw [h.symmetric,hx'];exact hx _
    change removeAxis v (R x) = x
    rw [removeAxis,hx']
    unfold v axisOf
    rw [rowRead_scale,hz,mul_zero,zero_smul,sub_zero]

end
end V8.RealModel
