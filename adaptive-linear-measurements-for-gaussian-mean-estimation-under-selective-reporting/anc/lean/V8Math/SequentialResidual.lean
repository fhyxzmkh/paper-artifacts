import V8Math.NullProjector

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 220000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ}

def residualMap : {m : ℕ} → (Fin m → I → ℝ) → (I → ℝ) → I → ℝ
  | 0, _ => id
  | m+1, B => fun x =>
      removeAxis (axisOf (residualMap (pastRows B) (B (Fin.last m)))) (residualMap (pastRows B) x)

theorem residualMap_spec (B : Fin n → I → ℝ) : NullProjector B (residualMap B) := by
  induction n with
  | zero =>
    rw [residualMap]
    exact ⟨fun _ _ => rfl,fun _ i => Fin.elim0 i,fun _ _ => rfl⟩
  | succ n ih =>
    rw [residualMap]
    exact next_nullProjector (ih _)

omit [Fintype I] in
theorem pastRows_meas :
    Measurable (pastRows (n := n) (I := I)) := by
  apply Measurable.of_eval
  intro i
  exact measurable_pi_apply i.castSucc

theorem residualMap_meas (n : ℕ) :
    Measurable (fun p : (Fin n → I → ℝ) × (I → ℝ) => residualMap p.1 p.2) := by
  induction n with
  | zero =>
    simp only [residualMap,id_eq]
    exact measurable_snd
  | succ n ih =>
    have hp : Measurable (fun p : (Fin (n+1) → I → ℝ) × (I → ℝ) => pastRows p.1) :=
      pastRows_meas.comp measurable_fst
    have hb : Measurable (fun p : (Fin (n+1) → I → ℝ) × (I → ℝ) => p.1 (Fin.last n)) :=
      (measurable_pi_apply _).comp measurable_fst
    have h₁ := axisOf_meas.comp (ih.comp (hp.prodMk hb))
    have h₂ := ih.comp (hp.prodMk measurable_snd)
    simp only [residualMap]
    have hg := removeAxis_meas.comp (h₁.prodMk h₂)
    simpa only [Function.comp_def] using hg

def redraw (B : Fin n → I → ℝ) (x y : I → ℝ) := x+residualMap B (y-x)

theorem redraw_meas :
    Measurable (fun p : (Fin n → I → ℝ) × (I → ℝ) × (I → ℝ) => redraw p.1 p.2.1 p.2.2) := by
  have hm : Measurable (fun p : (Fin n → I → ℝ) × (I → ℝ) × (I → ℝ) =>
      (p.1,p.2.2-p.2.1)) := measurable_fst.prodMk (measurable_snd.snd.sub measurable_snd.fst)
  have hr := (residualMap_meas (I := I) n).comp hm
  have hg := measurable_snd.fst.add hr
  simpa only [Function.comp_def,Pi.add_def,redraw] using hg

theorem redraw_answers (B : Fin n → I → ℝ) (x y : I → ℝ) (j : Fin n) :
    rowRead (B j) (redraw B x y) = rowRead (B j) x := by
  rw [redraw,rowRead_snd_add,(residualMap_spec B).silent _ j,add_zero]

theorem redraw_twice (B : Fin n → I → ℝ) (x y z : I → ℝ) :
    redraw B (redraw B x y) z = redraw B x z := by
  have h := residualMap_spec B
  unfold redraw
  rw [h.sub z,h.add,h.idempotent,h.sub z]
  abel

theorem redraw_step (B : Fin (n+1) → I → ℝ) (x y z : I → ℝ) :
    redraw B (redraw (pastRows B) x z) y =
      redraw (pastRows B) x
        (exchangeAxis (residualMap (pastRows B) (B (Fin.last n))) (y,z)) := by
  let R := residualMap (pastRows B)
  let v := axisOf (R (B (Fin.last n)))
  have h : NullProjector (pastRows B) R := residualMap_spec _
  have hv : R v = v := h.axis _
  have hw (w : I → ℝ) : rowRead v (R w) = rowRead v w := by rw [← h.symmetric,hv]
  have he : rowRead v (redraw (pastRows B) x z) = rowRead v z := by
    change rowRead v (x+R (z-x)) = _
    rw [rowRead_snd_add,hw,rowRead_snd_sub]
    ring
  let u := redraw (pastRows B) x z
  have hh : u + R (y-u) = x + R (y-x) := redraw_twice _ _ _ _
  change u + (R (y-u) - rowRead v (R (y-u)) • v) =
    x + R (y-rowRead v y • v+rowRead v z • v-x)
  rw [hw,rowRead_snd_sub,show rowRead v u = rowRead v z from he,sub_smul,
    ← add_sub_assoc,hh,h.sub y x,h.sub _ x,h.add,h.sub,h.scale,h.scale,hv]
  abel

end
end V8.RealModel
