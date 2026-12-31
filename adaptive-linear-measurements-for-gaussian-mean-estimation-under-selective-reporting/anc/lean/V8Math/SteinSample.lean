import V8Math.SteinIndependent

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def rampSign (b : Bool) : ℝ := if b then 0.012 else -0.012

theorem rampSign_abs (b : Bool) : |rampSign b| = 0.012 := by
  cases b <;> norm_num [rampSign]

def millDuo (I : Type) : RampDuo (Option I) where
  branch b := {
    level := fun i => i.elim 0 (fun _ => rampSign b)
    bound := fun i => by cases i <;> simp [rampSign_abs]; norm_num }

variable {I : Type} [Fintype I]

theorem millDuo_law (I : Type) [Fintype I] (b : Bool) (d : ℝ) :
    ((millDuo I).branch b).law d = Measure.pi (centerLaws I (millSignal (rampSign b) d)) := by
  rw [RampField.law]
  congr 1
  ext i : 1
  cases i with
  | none => exact millSignal_zero d
  | some i => rfl

theorem millDuo_join (I : Type) [Fintype I] (b : Bool) (d : ℝ) :
    MeasurePreserving (splitRow I).symm (centerInput I (millSignal (rampSign b) d))
      (((millDuo I).branch b).law d) := by
  let _ := (mill_signed_band (rampSign_abs b).le d).1
  rw [millDuo_law]
  exact center_join _ _

theorem rampScore_zero (d x : ℝ) : rampScore 0 d x = 0 := by simp [rampScore]

theorem millDuo_rate (b : Bool) (d : ℝ) (w : Option I → ℝ) (x : (I → ℝ) × ℝ) :
    ((millDuo I).branch b).rate d w ((splitRow I).symm x) =
      rowRead (fun i => w (some i)) (rampScore (rampSign b) d ∘ x.1) := by
  rw [RampField.rate,Fintype.sum_option]
  change w none*rampScore 0 d x.2+_ = _
  rw [rampScore_zero,mul_zero,zero_add]
  rfl

theorem millDuo_kernel (b : Bool) (d : ℝ) (w c : Option I → ℝ) (hc : rowRead w c = 0)
    (x : (I → ℝ) × ℝ) :
    (millDuo I).kernelRow d c w (b,(splitRow I).symm x) =
    rowRead (fun i => c (some i)*w (some i))
      ((fun t => millKappa (rampSign b) d t-1) ∘ x.1) := by
  rw [rowRead_symm,rowRead,Fintype.sum_option] at hc
  rw [RampDuo.kernelRow,Fintype.sum_option]
  change c none*w none*millKappa 0 d x.2+
    (∑ i, c (some i)*w (some i)*millKappa (rampSign b) d (x.1 i)) = _
  rw [millKappa_zero]
  simp only [rowRead,Function.comp_apply,mul_sub,mul_one,Finset.sum_sub_distrib]
  linarith only [hc]

end
end V8.RealModel
