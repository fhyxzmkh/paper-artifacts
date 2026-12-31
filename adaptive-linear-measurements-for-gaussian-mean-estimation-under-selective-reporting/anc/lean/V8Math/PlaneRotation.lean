import V8Math.NormalCoeff
import V8Math.MarginalLikelihood

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def planeMatrix (a b : ℝ) : Option Unit → Option Unit → ℝ
  | none, none => -a
  | none, some _ => b
  | some _, none => b
  | some _, some _ => a

def planeRotate (a b : ℝ) (r : ℝ × ℝ) := (a*r.1+b*r.2, b*r.1-a*r.2)

theorem planeMatrix_ortho {a b : ℝ} (hab : a^2+b^2 = 1) : OrthoRows (planeMatrix a b) := by
  classical
  intro i j
  cases i <;> cases j <;> simp [planeMatrix,Fintype.sum_option] <;> nlinarith

def readTwo (y : Option Unit → ℝ) := (y (some ()),y none)

theorem readTwo_preserving :
    MeasurePreserving readTwo (gaussianRows (Option Unit)) (standardG.prod standardG) := by
  have hi : MeasurePreserving (fun y : Unit → ℝ => y ()) (gaussianRows Unit) standardG :=
    measurePreserving_eval (fun _ : Unit => standardG) ()
  have hid : MeasurePreserving id standardG standardG := ⟨measurable_id,Measure.map_id⟩
  exact (hi.prod hid).comp (splitRow_preserving Unit)

theorem planeRotate_meas (a b : ℝ) : Measurable (planeRotate a b) := by
  unfold planeRotate
  fun_prop

theorem planeRotate_involution {a b : ℝ} (hab : a^2+b^2 = 1) :
    Function.Involutive (planeRotate a b) := by
  intro z
  ext <;> simp only [planeRotate]
  · linear_combination z.1 * hab
  · linear_combination z.2 * hab

theorem planeRotate_preserving {a b : ℝ} (hab : a^2+b^2 = 1) :
    MeasurePreserving (planeRotate a b) (standardG.prod standardG) (standardG.prod standardG) := by
  have h0 := readTwo_preserving
  have h := h0.comp (gaussianRows_preserving (planeMatrix_ortho hab))
  have e : readTwo ∘ observeRows (planeMatrix a b) = planeRotate a b ∘ readTwo := by
    funext y
    ext <;> simp [readTwo,planeRotate,observeRows,rowRead,planeMatrix,Fintype.sum_option] <;> ring
  rw [e] at h
  refine ⟨planeRotate_meas a b,?_⟩
  have hm := h.map_eq
  rw [← Measure.map_map (planeRotate_meas a b) h0.measurable,h0.map_eq] at hm
  exact hm

def planeMix (a b : ℝ) (r : ℝ × ℝ) := a*r.1+b*r.2

theorem planeMix_preserving {a b : ℝ} (hab : a^2+b^2=1) :
    MeasurePreserving (planeMix a b) (standardG.prod standardG) standardG :=
  (measurePreserving_fst (ν := standardG)).comp (planeRotate_preserving hab)

theorem planeMix_rotate {a b : ℝ} (hab : a^2+b^2=1) (r : ℝ × ℝ) :
    planeMix a b (planeRotate a b r) = r.1 :=
  congrArg Prod.fst (planeRotate_involution hab r)

theorem shiftLikelihood_rotate {a b : ℝ} (hab : a^2+b^2=1) (t : ℝ) (r : ℝ × ℝ) :
    shiftLikelihood t (planeRotate a b r).1 =
      shiftLikelihood (a*t) r.1 * shiftLikelihood (b*t) r.2 := by
  simp only [planeRotate,shiftLikelihood,← Real.exp_add]
  congr 1
  linear_combination t^2/2 * hab

end
end V8.RealModel
