import V8Math.HeatFrame

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {ι κ : Type} [Fintype κ] (B : κ → ι → ℝ) (u : ι → HeatDatum)

theorem leverage_nonneg (i : ι) : 0 ≤ leverage B i :=
  Finset.sum_nonneg (fun _ _ => sq_nonneg _)

theorem axisArg_direction (i j : ι) (x : κ → ℝ) (s : ℝ) :
    HasDerivAt (fun r : ℝ => axisArg B j (x+r • readColumn B i)) (gramEntry B i j) s := by
  have h := ((hasDerivAt_id' s).mul_const (gramEntry B j i)).const_add (axisArg B j x)
  simp only [one_mul] at h
  rw [gram_symm]
  simp only [axisArg,rowRead_line]
  exact h

theorem frameLog_direction (i j : ι) (x : κ → ℝ) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => frameLog B u j (t,x+r • readColumn B i))
      (Real.cos t * (frameD B u j (t,x+s • readColumn B i)*gramEntry B i j)) s := by
  have h := ((heatLog_dz (√(leverage B j)) t _ (u j)).comp s
    (axisArg_direction B i j x s)).const_mul (leverage B j)
  convert h using 1
  · rfl
  dsimp only [frameD,Function.uncurry,heatPoint]
  ring

theorem frameD_direction (i : ι) (x : κ → ℝ) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => frameD B u i (t,x+r • readColumn B i))
      (Real.cos t*frameE B u i (t,x+s • readColumn B i)) s := by
  have h := ((heatD_dz (√(leverage B i)) t _ (u i)).comp s
    (axisArg_direction B i i x s)).const_mul (leverage B i)
  rw [gram_diag] at h
  convert h using 1
  · rfl
  dsimp only [frameE,Function.uncurry,heatPoint]
  ring

theorem frameLog_time (i : ι) (x : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun r => frameLog B u i (r,x)) (Real.sin t * frameT B u i (t,x)) t := by
  have h := (heatLog_dt (√(leverage B i)) t (axisArg B i x) (u i)).const_mul (leverage B i)
  rw [Real.sq_sqrt (leverage_nonneg B i)] at h
  convert h using 1
  · rfl
  dsimp only [frameT,frameE,frameD,Function.uncurry,heatPoint]
  ring

variable [Fintype ι]

def frameGram (i : ι) (p : ℝ × (κ → ℝ)) := ∑ j, frameD B u j p * gramEntry B i j

theorem frameProduct_direction (i : ι) (x : κ → ℝ) (s t : ℝ) :
    HasDerivAt (fun r : ℝ => frameProduct B u (t,x+r • readColumn B i))
      (frameProduct B u (t,x+s • readColumn B i)* (Real.cos t *
          frameGram B u i (t,x+s • readColumn B i))) s := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j r => frameLog B u j (t,x+r • readColumn B i))
    (fun j _ => frameLog_direction B u i j x s t)).exp
  rw [← Finset.mul_sum] at h
  exact h

theorem frameProduct_time (x : κ → ℝ) (t : ℝ) :
    HasDerivAt (fun r => frameProduct B u (r,x))
      (frameProduct B u (t,x)*(Real.sin t * ∑ i, frameT B u i (t,x))) t := by
  have h := (HasDerivAt.fun_sum (u := Finset.univ)
    (A := fun j r => frameLog B u j (r,x)) (fun j _ => frameLog_time B u j x t)).exp
  rw [← Finset.mul_sum] at h
  exact h

end
end V8.RealModel
