import V8Math.SteinPull

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def millPlus (d : ℝ) := millSignal 0.012 d
def millMinus (d : ℝ) := millSignal (-0.012) d

variable {I J : Type} [Fintype I] [Fintype J] {d : ℝ} {B : J → Option I → ℝ} {p : ℕ}

theorem millPlus_band (d : ℝ) : InBand (0.012*millBeta d) 0.012 (millPlus d) :=
  millSignal_band (by norm_num) d

theorem millMinus_eq (d : ℝ) :
    millMinus d = (millPlus d).map (fun x => -x) :=
  millSignal_neg _ _ (by norm_num)

theorem millMinus_band (d : ℝ) : InBand (-(0.012*millBeta d)) 0.012 (millMinus d) := by
  rw [millMinus_eq];exact (millPlus_band d).reflect

instance millPlus_prob (d : ℝ) : IsProbabilityMeasure (millPlus d) := (millPlus_band d).1
instance millMinus_prob (d : ℝ) : IsProbabilityMeasure (millMinus d) := (millMinus_band d).1

def millJoin (I : Type) (x : Bool × ((I → ℝ) × ℝ)) := (x.1,appendReal x.2.1 x.2.2)

theorem mill_join_law (I : Type) [Fintype I] (d : ℝ) :
    MeasurePreserving (millJoin I) (centerPair I (millPlus d) (millMinus d)) ((millDuo I).law d) := by
  have he : millJoin I = fun x : Bool × ((I → ℝ) × ℝ) => (x.1,(splitRow I).symm x.2) := by
    funext x
    refine Prod.ext rfl ?_
    funext i
    cases i <;> rfl
  rw [he]
  exact fairLaw_transport (millDuo_join I true d) (millDuo_join I false d)

theorem mill_stein (h : MillRange (Fintype.card I) p d) (ho : OrthoRows B)
    (hs : CenterSpace 0.1 B) (hm : Fintype.card J ≤ p) :
    |millCross (millPlus d) (millMinus d) B (millAxis0 I 0.1)| ≤ millC (Fintype.card I) p d := by
  have ht := steinRead_meas B
  obtain ⟨b,hv,hb⟩ := conditionalView_bounded ht fairSign_meas fairSign_bound ((millDuo I).law d)
  have hp := ConditionalView.pull (mill_join_law I d) ht fairSign_meas
      (fairSign_bound.integrable fairSign_meas) hv
  have hx : steinRead B ∘ millJoin I = centerRead B := rfl
  have hy : fairSign ∘ millJoin I = fairSign := rfl
  rw [hx,hy] at hp
  let P := centerPair I (millPlus d) (millMinus d)
  let c := millAxis0 I 0.1
  have he : fitted P (centerRead B) fairSign =ᵐ[P] b ∘ centerRead B :=
    (forecast_view P (centerRead B) fairSign).2.trans hp.2.symm
  have mg : Measurable (fun x => b (steinRead B x)*rowRead c x.2) :=
    (hv.1.comp ht).mul ((rowRead_meas _).comp measurable_snd)
  have hu := mill_duo_cross h ho hs hm hv hb
  rw [preserved_integral (mill_join_law I d) mg] at hu
  have hf : (fun x => fitted P (centerRead B) fairSign x * fairDir c x) =ᵐ[P]
      (fun x => b (centerRead B x)*fairDir c x) := by
    filter_upwards [he] with x h'
    exact congrArg (fun v => v*fairDir c x) h'
  have hz : (fun x => b (steinRead B (millJoin I x))*rowRead c (millJoin I x).2) =
      fun x => b (centerRead B x)*fairDir c x := by
    funext x
    rfl
  rw [hz] at hu
  rw [millCross,integral_congr_ae hf]
  exact hu

end
end V8.RealModel
