import V8Math.RegressRow
import V8Math.ConditionalGaussian
import V8Math.SuccessiveSampler

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I]

theorem regression_replace {a b : I → ℝ} {d u : ℝ} (hd : 0 < d)
    (ha : rowRead a a = d) (hb : rowRead b b = u) (hc : rowRead b a = u) (μ : ℝ) :
    (gaussianRows I).map (fun x => (μ+rowRead a x,rowRead b x)) =
      ((gaussianRows I).prod standardG).map (fun p =>
        (μ+rowRead a p.1,u*(μ+rowRead a p.1-μ)/d+√(u-u^2/d)*p.2)) := by
  let F := fun p : ℝ × ℝ => (μ+p.1,u*(μ+p.1-μ)/d+√(u-u^2/d)*p.2)
  have mf : Measurable F := by unfold F; fun_prop
  let g := fun x : ℝ => normRow a*x
  have mg : Measurable g := measurable_id'.const_mul _
  have hp : MeasurePreserving (rowRead a) (gaussianRows I) (standardG.map g) :=
    ⟨rowRead_meas _,rowRead_law _⟩
  have hq : MeasurePreserving g standardG (standardG.map g) := ⟨mg,rfl⟩
  have he := (map_before_preserving (hq.prod (MeasurePreserving.id standardG)) mf).symm.trans
    (map_before_preserving (hp.prod (MeasurePreserving.id standardG)) mf)
  refine (regression_moments hd ha hb hc μ).2.trans (Eq.trans ?_ he)
  congr 1
  funext p
  rcases p with ⟨x,y⟩
  simp only [Function.comp_apply,F,g,Prod.map_apply,id_eq,add_sub_cancel_left,
    show normRow a = √d by rw [normRow,ha]]
  congr 1
  ring

def regressMean {T : Type} (μ d u : T → ℝ) (p : T × ℝ) :=
  u p.1*(p.2-μ p.1)/d p.1

def regressVar {T : Type} (d u : T → ℝ) (p : T × ℝ) :=
  u p.1-u p.1^2/d p.1

variable {X T : Type} [MeasurableSpace X] [MeasurableSpace T] {P : Measure X}
    [IsProbabilityMeasure P] {t : X → T} {z v : X → ℝ} {a b : T → I → ℝ}
    {μ d u : T → ℝ}

theorem regression_sampler
    (h : ConditionalSampler P t (fun x => (z x,v x)) (gaussianRows I)
      (fun p => (μ p.1+rowRead (a p.1) p.2,rowRead (b p.1) p.2)))
    (mm : Measurable μ) (md : Measurable d) (mu : Measurable u)
    (hd : ∀ y, 0 < d y) (ha : ∀ y, rowRead (a y) (a y) = d y)
    (hb : ∀ y, rowRead (b y) (b y) = u y) (hc : ∀ y, rowRead (b y) (a y) = u y) :
    ConditionalSampler P (fun x => (t x,z x)) v standardG
      (normalDraw (regressMean μ d u) (regressVar d u)) := by
  have hm : Measurable (regressMean μ d u) := by unfold regressMean;fun_prop
  have hv : Measurable (regressVar d u) := by unfold regressVar;fun_prop
  apply h.extend (normalDraw_meas hm hv)
  intro y
  exact regression_replace (hd y) (ha y) (hb y) (hc y) (μ y)

end
end V8.RealModel
