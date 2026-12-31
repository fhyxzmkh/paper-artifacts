import V8Math.ListReader

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem map_by_slices {W X Y Z : Type} [MeasurableSpace W] [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] (P : Measure W)
    {Q : Measure X} {R : Measure Y} [SFinite Q] [SFinite R]
    {F : W × X → Z} {G : W × Y → Z} (mF : Measurable F) (mG : Measurable G)
    (h : ∀ w, Q.map (fun x => F (w,x)) = R.map (fun y => G (w,y))) :
    (P.prod Q).map F = (P.prod R).map G := by
  ext s hs
  rw [Measure.map_apply mF hs,Measure.map_apply mG hs,Measure.prod_apply (mF hs),
    Measure.prod_apply (mG hs)]
  apply lintegral_congr
  intro w
  have h₁ : Measurable (fun x => F (w,x)) := mF.comp (measurable_const.prodMk measurable_id)
  have h₂ : Measurable (fun y => G (w,y)) := mG.comp (measurable_const.prodMk measurable_id)
  have he := congrArg (fun μ : Measure Z => μ s) (h w)
  rw [Measure.map_apply h₁ hs,Measure.map_apply h₂ hs] at he
  exact he

theorem map_before_preserving {X Y Z : Type} [MeasurableSpace X]
    [MeasurableSpace Y] [MeasurableSpace Z] {P : Measure X} {Q : Measure Y} {f : X → Y}
    (h : MeasurePreserving f P Q) {g : Y → Z} (mg : Measurable g) :
    Q.map g = P.map (g ∘ f) := by rw [← Measure.map_map mg h.measurable,h.map_eq]

theorem draw_head (P : Measure ℝ) [IsProbabilityMeasure P] (m : ℕ) :
    MeasurePreserving (fun w : Fin (m+1) → ℝ => (w 0,fun i : Fin m => w i.succ))
      (copies P (m+1)) (P.prod (copies P m)) :=
  measurePreserving_piFinSuccAbove (fun _ : Fin (m+1) => P) 0

namespace ListReader
variable {I S : Type} [Fintype I] [MeasurableSpace I] [MeasurableSingletonClass I]
    [MeasurableSpace S] [DecidableEq I]

theorem replay_cache (d : ListReader I S) (P : Measure ℝ) [IsProbabilityMeasure P]
    (m : ℕ) (s : S) (c : ReadCache I) :
    (listLaw I P).map (fun x => d.visit m s (fillList c x)) =
      (copies P m).map (d.replay m (s,c)) := by
  induction m generalizing s c with
  | zero =>
    simp [visit,replay,Measure.map_const]
  | succ m ih =>
    let F := fun x => d.visit (m+1) s (fillList c x)
    have mf : Measurable F := (d.visit_meas (m+1)).comp
      ((measurable_const (a := s)).prodMk (fillList_meas c))
    let G := fun p : ℝ × (Fin m → ℝ) => d.replay m (d.supply (s,c) p.1) p.2
    have mg : Measurable G :=
      (d.replay_meas m).comp ((d.supply_meas.comp (measurable_const.prodMk measurable_fst)).prodMk
        measurable_snd)
    have h₁ := freshAt_law P (d.choose s)
    have h₂ := draw_head P m
    refine (map_before_preserving h₁ mf).trans (Eq.trans ?_ (map_before_preserving h₂ mg))
    apply map_by_slices P (mf.comp h₁.measurable) mg
    intro z
    have he : (fun x => (F ∘ freshAt (d.choose s)) (z,x)) =
        fun x => d.visit m (d.supply (s,c) z).1 (fillList (d.supply (s,c) z).2 x) := by
      funext x
      obtain ⟨h₃,h₄⟩ := fill_fresh c (d.choose s) z x
      simp only [Function.comp_apply,F,visit,h₃,h₄,supply]
    rw [he]
    exact ih _ _
end ListReader

end
end V8.RealModel
