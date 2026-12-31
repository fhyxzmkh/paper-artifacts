import V8Math.RotatedScore

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 140000
namespace V8.RealModel
noncomputable section

abbrev Group3 := ℝ × ℝ × ℝ
abbrev groupG := standardG.prod planeG

def groupU (p : Group3) := (p.1+p.2.1)/√2
def groupT (p : Group3) :=
  if |groupU p| ≤ 1/2 then capScore 4 (groupU p) + capScore 2 p.2.2
  else capScore 2 p.1 + capScore 2 p.2.1
def groupFull (p : Group3) := capScore 2 p.1 + capScore 2 p.2.1 + capScore 2 p.2.2
def groupSum (p : Group3) := p.1+p.2.1+p.2.2
def switchT (v : ℝ) (p : ℝ × ℝ) :=
  if |v| ≤ 1/2 then capScore 4 v + capScore 2 p.2 else capH v p.1
def turnPair (p : Group3) : Group3 := ((p.1+p.2.1)/√2,(p.1-p.2.1)/√2,p.2.2)

theorem turnPair_preserving : MeasurePreserving turnPair groupG groupG := by
  have h := measurePreserving_prodAssoc standardG standardG standardG
  have hr := (planeRotate_preserving halfNoise_rotation).prod (MeasurePreserving.id standardG)
  have hh := h.comp (hr.comp h.symm)
  have he : turnPair =
      (MeasurableEquiv.prodAssoc : (ℝ × ℝ) × ℝ ≃ᵐ Group3) ∘
      (Prod.map (planeRotate halfNoise halfNoise) (id : ℝ → ℝ) ∘ MeasurableEquiv.prodAssoc.symm) := by
    ext p
    · change (p.1+p.2.1)/√2 = halfNoise*p.1+halfNoise*p.2.1
      rw [halfNoise_eq_div]
      ring
    · change (p.1-p.2.1)/√2 = halfNoise*p.1-halfNoise*p.2.1
      rw [halfNoise_eq_div]
      ring
    · rfl
  rw [he]
  exact hh

theorem turnPair_involution (p : Group3) : turnPair (turnPair p) = p := by
  have he : √(2:ℝ)^2 = 2 := Real.sq_sqrt (by norm_num)
  ext <;> simp only [turnPair] <;> field_simp <;> rw [he] <;> ring

theorem groupU_turnPair (p : Group3) : groupU (turnPair p) = p.1 :=
  congrArg Prod.fst (turnPair_involution p)

theorem groupT_rotate (p : Group3) : groupT (turnPair p) = switchT p.1 p.2 := by
  rw [groupT,groupU_turnPair]
  rfl

theorem switchT_rotate (p : Group3) : switchT (turnPair p).1 (turnPair p).2 = groupT p := by
  rw [← groupT_rotate,turnPair_involution]

theorem groupFull_rotate (p : Group3) :
    groupFull (turnPair p) = capH p.1 p.2.1 + capScore 2 p.2.2 := rfl

theorem groupSum_rotate (p : Group3) :
    groupSum (turnPair p) = (2/√2)*p.1 + p.2.2 := by
  simp only [groupSum,turnPair]
  ring

theorem groupLeft_preserving :
    MeasurePreserving (fun p : Group3 => (p.1,p.2.1)) groupG planeG :=
  (MeasurePreserving.id standardG).prod (measurePreserving_fst (ν := standardG))

theorem groupRight_preserving :
    MeasurePreserving (fun p : Group3 => p.2.2) groupG standardG :=
  (measurePreserving_snd (μ := standardG)).comp measurePreserving_snd

theorem FourthLp.ite {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    {f g : Ω → ℝ} {p : Ω → Prop} [DecidablePred p] (hp : MeasurableSet {x | p x})
    (hf : FourthLp f P) (hg : FourthLp g P) :
    FourthLp (fun x => if p x then f x else g x) P := by
  let _ : DecidablePred (fun x => x ∈ {x | p x}) := fun x => inferInstanceAs (Decidable (p x))
  exact FourthLp.branch hp hf hg

theorem switchT_measSet : MeasurableSet {p : Group3 | |p.1| ≤ 1/2} :=
  measurableSet_le continuous_fst.abs.measurable measurable_const

theorem switchT_inside : FourthLp (fun p : Group3 => capScore 4 p.1+capScore 2 p.2.2) groupG :=
  ((capScore_fourLp 4).comp (measurePreserving_fst (ν := planeG))).add
    ((capScore_fourLp 2).comp groupRight_preserving)

theorem switchT_outside : FourthLp (fun p : Group3 => capH p.1 p.2.1) groupG := by
  simpa only [Function.uncurry_apply_pair] using capH_plane_lp.comp groupLeft_preserving

theorem switchT_lp : FourthLp (Function.uncurry switchT) groupG := by
  unfold Function.uncurry switchT
  exact FourthLp.ite (p := fun p : Group3 => |p.1| ≤ 1/2) switchT_measSet switchT_inside switchT_outside

theorem groupT_lp : FourthLp groupT groupG := by
  rw [show groupT = fun p => Function.uncurry switchT (turnPair p) from
    funext fun p => (switchT_rotate p).symm]
  exact switchT_lp.comp turnPair_preserving

theorem groupT_meas : Measurable groupT := by
  have h (n : ℕ) := (capScore_continuous n).measurable
  have hu : Measurable groupU := by unfold groupU; fun_prop
  unfold groupT
  exact Measurable.ite (measurableSet_le (continuous_abs.measurable.comp hu) measurable_const)
    (((h 4).comp hu).add ((h 2).comp measurable_snd.snd))
    (((h 2).comp measurable_fst).add ((h 2).comp measurable_snd.fst))

end
end V8.RealModel
