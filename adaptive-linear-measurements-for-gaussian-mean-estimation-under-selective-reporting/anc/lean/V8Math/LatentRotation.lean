import V8Math.BatchEnergy
import V8Math.PlaneRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {v : NNReal} {ρ s r b τ : ℝ}

def refScale (v : NNReal) (ρ s : ℝ) := Real.sqrt (ρ^2*v+s^2)

theorem refScale_pos (v : NNReal) (ρ : ℝ) (hs : 0 < s) : 0 < refScale v ρ s := by
  unfold refScale
  positivity

theorem refScale_sq (v : NNReal) (ρ s : ℝ) : refScale v ρ s ^ 2 = ρ^2*v+s^2 :=
  Real.sq_sqrt (by positivity)

theorem standard_scale (v : NNReal) :
    MeasurePreserving (fun x => √(v:ℝ)*x) standardG (gaussianReal 0 v) := by
  refine ⟨by fun_prop,?_⟩
  unfold standardG
  rw [gaussianReal_map_const_mul,mul_zero,mul_one]
  congr 1
  exact NNReal.eq (Real.sq_sqrt v.coe_nonneg)

def pairChange (v : NNReal) (r b : ℝ) (p : (I → ℝ) × (I → ℝ)) :=
  (fun i => √(v:ℝ)*latentCoord i r b p,fun i => b*p.1 i-r*p.2 i)

theorem pairChange_law (I : Type) [Fintype I] (v : NNReal) (hrb : r^2+b^2=1) :
    MeasurePreserving (pairChange v r b) (PairReference I)
      ((Measure.pi fun _ : I => gaussianReal 0 v).prod (gaussianRows I)) := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ I
    (fun _ => standardG) (fun _ => standardG)
  have hh := measurePreserving_pi (fun _ : I => standardG.prod standardG)
    (fun _ => standardG.prod standardG) (f := fun _ => planeRotate r b)
    (fun _ => planeRotate_preserving hrb)
  have hv := measurePreserving_pi (fun _ : I => standardG)
    (fun _ => gaussianReal 0 v) (f := fun _ x => √(v:ℝ)*x) (fun _ => standard_scale v)
  exact (hv.prod (MeasurePreserving.id (gaussianRows I))).comp (h.comp (hh.comp h.symm))

structure ReferenceAxes (v : NNReal) (ρ s τ r b : ℝ) : Prop where
  positive : 0 < τ
  unit : r^2+b^2=1
  residual : r^2 < 1
  latent : ρ*√(v:ℝ)=τ*r
  noise : s=τ*b

theorem referenceAxes (v : NNReal) (ρ : ℝ) (hs : 0 < s) :
    ReferenceAxes v ρ s (refScale v ρ s) (ρ*√(v:ℝ)/refScale v ρ s) (s/refScale v ρ s) := by
  have ht := refScale_pos v ρ hs
  have hu : (ρ*√(v:ℝ)/refScale v ρ s)^2+(s/refScale v ρ s)^2=1 := by
    rw [div_pow,div_pow,← add_div,mul_pow,Real.sq_sqrt v.coe_nonneg,← refScale_sq]
    exact div_self (by positivity)
  exact ⟨ht,hu,by linarith [sq_pos_of_pos (div_pos hs ht)],
    (mul_div_cancel₀ _ ht.ne').symm,(mul_div_cancel₀ _ ht.ne').symm⟩

omit [Fintype I] in
theorem ReferenceAxes.collapse (h : ReferenceAxes v ρ s τ r b) (p : (I → ℝ) × (I → ℝ))
    (μ : ℝ) (i : I) :
    μ+ρ*(pairChange v r b p).1 i+s*(pairChange v r b p).2 i = μ+τ*p.1 i := by
  simp only [pairChange,latentCoord,← mul_assoc,h.latent,h.noise]
  linear_combination τ*p.1 i*h.unit

end
end V8.RealModel
