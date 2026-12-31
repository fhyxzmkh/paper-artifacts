import V8Math.AntiPeriodic
import V8Math.PlaneRotation

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {κ : Type}

abbrev RowPair (κ : Type) := (κ → ℝ) × (κ → ℝ)

def rotateRows (t : ℝ) (r : RowPair κ) : RowPair κ :=
  (fun i => Real.cos t*r.1 i + Real.sin t*r.2 i,
   fun i => Real.sin t*r.1 i - Real.cos t*r.2 i)

theorem rotateRows_cont (κ : Type) : Continuous (Function.uncurry (rotateRows (κ := κ))) := by
  unfold Function.uncurry rotateRows
  fun_prop

theorem rotateRows_shift (t : ℝ) (r : RowPair κ) :
    rotateRows (t+π/2) r = (-(rotateRows t r).2,(rotateRows t r).1) := by
  ext i <;> simp only [rotateRows,Real.cos_add_pi_div_two,Real.sin_add_pi_div_two,
    Pi.neg_apply] <;> ring

theorem rotateRows_first (t : ℝ) (r : RowPair κ) (i : κ) :
    HasDerivAt (fun s => (rotateRows s r).1 i) (-(rotateRows t r).2 i) t := by
  convert ((Real.hasDerivAt_cos t).mul_const (r.1 i)).add
    ((Real.hasDerivAt_sin t).mul_const (r.2 i)) using 1
  · rfl
  dsimp only [rotateRows]
  ring

theorem rotateRows_second (t : ℝ) (r : RowPair κ) (i : κ) :
    HasDerivAt (fun s => (rotateRows s r).2 i) ((rotateRows t r).1 i) t := by
  convert ((Real.hasDerivAt_sin t).mul_const (r.1 i)).sub
    ((Real.hasDerivAt_cos t).mul_const (r.2 i)) using 1
  · rfl
  dsimp only [rotateRows]
  ring

variable [Fintype κ]

def pairRows (κ : Type) [Fintype κ] := (gaussianRows κ).prod (gaussianRows κ)
instance pairRows_prob (κ : Type) [Fintype κ] : IsProbabilityMeasure (pairRows κ) := by
  unfold pairRows
  infer_instance

theorem rotateRows_preserving (κ : Type) [Fintype κ] (t : ℝ) :
    MeasurePreserving (rotateRows t) (pairRows κ) (pairRows κ) := by
  have h := measurePreserving_arrowProdEquivProdArrow ℝ ℝ κ
    (fun _ => standardG) (fun _ => standardG)
  have hr := measurePreserving_pi (fun _ : κ => standardG.prod standardG)
    (fun _ => standardG.prod standardG) (f := fun _ => planeRotate (Real.cos t) (Real.sin t))
      (fun _ => planeRotate_preserving (Real.cos_sq_add_sin_sq t))
  exact h.comp (hr.comp h.symm)

def HasRowGradient (F : (κ → ℝ) → ℝ) (G : (κ → ℝ) → κ → ℝ) : Prop :=
  ∀ (x : ℝ → κ → ℝ) (v : κ → ℝ) (t : ℝ),
    (∀ i, HasDerivAt (fun s => x s i) (v i) t) →
      HasDerivAt (fun s => F (x s)) (rowRead (G (x t)) v) t

def rowDifference (F : (κ → ℝ) → ℝ) (r : RowPair κ) := F r.1 - F r.2
def gradientTest (G : (κ → ℝ) → κ → ℝ) (r : RowPair κ) := rowRead (G r.1) r.2
def pairedSlope (G : (κ → ℝ) → κ → ℝ) (r : RowPair κ) :=
  -(gradientTest G r)-gradientTest G r.swap

theorem rowDifference_deriv {F : (κ → ℝ) → ℝ} {G : (κ → ℝ) → κ → ℝ} (hg : HasRowGradient F G)
    (r : RowPair κ) (t : ℝ) :
    HasDerivAt (fun s => rowDifference F (rotateRows s r)) (pairedSlope G (rotateRows t r)) t := by
  have h1 := hg (fun s => (rotateRows s r).1) (-(rotateRows t r).2) t (rotateRows_first t r)
  have h2 := hg (fun s => (rotateRows s r).2) (rotateRows t r).1 t (rotateRows_second t r)
  have hn (u v : κ → ℝ) : rowRead u (-v) = -rowRead u v := by
    simp [rowRead,Finset.sum_neg_distrib]
  rw [hn] at h1
  exact h1.sub h2

end
end V8.RealModel
