import V8Math.DesignBound

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {m : ℕ} {q : ScorePath} {h ε w D : ℝ}

omit [Fintype I] in
theorem plan_first_meas (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space) :
    Measurable d.first := Measurable.of_eval fun j => Measurable.of_eval (d.mfirst j)

theorem plan_price_int (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space)
    (hw : w ∈ Ioc (0:ℝ) 1) :
    Integrable (fun s => designPrice (d.first s) w) seed.law := by
  have hm : Measurable (fun s => designPrice (d.first s) w) :=
    (design_price_meas _ _).comp (plan_first_meas seed d)
  exact Integrable.of_bound hm.aestronglyMeasurable m (ae_of_all _ fun s => by
    obtain ⟨hl,hu⟩ := design_price_range (d.first s) hw
    rwa [Real.norm_eq_abs,abs_of_nonneg hl])

def averagePrice (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space) (w : ℝ) :=
  ∫ s, designPrice (d.first s) w ∂seed.law

theorem ScorePath.Budget.randomized (hb : q.Budget w D) (hq : q.Regular)
    (hh : h ∈ Ioc (0:ℝ) 1) (hp : InBand h ε (q.law 1)) (hm : InBand (-h) ε (q.law (-1)))
    (seed : QuerySeed) (d : LinearPlan I (Fin m) seed.space) (hd : AllowedPlan noConstraint false d) :
    h^2*(1-D*averagePrice seed d w) ≤ sSup (planLosses seed d ε) := by
  let _ := hp.1
  let _ := hm.1
  have hh₁ : h ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hh.1],hh.2⟩
  have hh₂ : -h ∈ Icc (-1:ℝ) 1 := ⟨by linarith [hh.2],by linarith [hh.1]⟩
  obtain ⟨i₁,e₁⟩ := plan_squareRisk seed d hh₁ (q.law 1)
  obtain ⟨i₂,e₂⟩ := plan_squareRisk seed d hh₂ (q.law (-1))
  have hc (s : seed.space) : 2*h^2*(1-D*designPrice (d.first s) w) ≤
      squareRisk (q.law 1) h (fun y => planOutput d (s,y))+
      squareRisk (q.law (-1)) (-h) (fun y => planOutput d (s,y)) := by
    obtain ⟨f,mf,bf,he⟩ := noFeedback_decoder seed d hd s
    rw [he]
    linarith only [hb.design hq (d.first s) mf bf hh.1]
  have it := (plan_price_int seed d hb.weight).const_mul D
  have hi := integral_mono (((integrable_const 1).sub' it).const_mul (2*h^2)) (i₁.add i₂) hc
  rw [integral_const_mul,integral_sub (integrable_const _) it,integral_const_mul,
    integral_const,probReal_univ,one_smul] at hi
  simp only [Pi.add_apply] at hi
  rw [integral_add i₁ i₂] at hi
  have hu := bddAbove_Icc.mono (planLosses_range seed d ε)
  have h₁ := le_csSup hu (show (∫ a, squareRisk (q.law 1) h (fun y => planOutput d (a,y)) ∂seed.law)
    ∈ planLosses seed d ε from ⟨h,hh₁,_,hp,e₁⟩)
  have h₂ := le_csSup hu (show (∫ a, squareRisk (q.law (-1)) (-h) (fun y => planOutput d (a,y)) ∂seed.law)
    ∈ planLosses seed d ε from ⟨-h,hh₂,_,hm,e₂⟩)
  unfold averagePrice
  linarith only [hi,h₁,h₂]

end
end V8.RealModel
