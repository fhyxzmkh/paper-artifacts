import V8Math.SeriesUnique
import V8Math.SignalSecond

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {f g : ℝ → ℝ}

/-- The normalized coefficient of the Gaussian likelihood transform. -/
def normalCoeff (hf : MemLp f 2 standardG) (n : ℕ) := gaussianSeries (hf.toLp f) n

theorem normalCoeff_transform (hf : MemLp f 2 standardG) (t : ℝ) :
    HasSum (fun n => normalCoeff hf n * tiltSeriesTerm t n)
      (∫ x, f x * shiftLikelihood t x ∂standardG) := by
  have hs := gaussianSeries_transform (hf.toLp f) t
  have he : (∫ x, hf.toLp f x * shiftLikelihood t x ∂standardG) =
      ∫ x, f x * shiftLikelihood t x ∂standardG := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp] with x hx
    rw [hx]
  rw [he] at hs
  exact hs

theorem normalCoeff_zero (hf : MemLp f 2 standardG) :
    normalCoeff hf 0 = ∫ y, f y ∂standardG := by
  rw [normalCoeff,gaussianSeries_zero]
  exact integral_congr_ae hf.coeFn_toLp

theorem normalCoeff_pair (hf : MemLp f 2 standardG) (hg : MemLp g 2 standardG) :
    HasSum (fun n => normalCoeff hf n * normalCoeff hg n) (∫ y, f y * g y ∂standardG) := by
  have hs := lp.hasSum_inner (𝕜 := ℝ) (gaussianSeries (hg.toLp g)) (gaussianSeries (hf.toLp f))
  rw [LinearIsometry.inner_map_map,L2.inner_def] at hs
  have he : (∫ y, inner ℝ (hg.toLp g y) (hf.toLp f y) ∂standardG) =
      ∫ y, f y * g y ∂standardG := by
    apply integral_congr_ae
    filter_upwards [hf.coeFn_toLp,hg.coeFn_toLp] with x hx hy
    simp only [RCLike.inner_apply,conj_trivial,hx,hy]
  rw [he] at hs
  simp only [RCLike.inner_apply,conj_trivial] at hs
  exact hs

theorem normalCoeff_parseval (hf : MemLp f 2 standardG) :
    HasSum (fun n => normalCoeff hf n ^2) (∫ y, f y^2 ∂standardG) := by
  simpa only [sq] using normalCoeff_pair hf hf

theorem normalCoeff_id :
    normalCoeff standardG_memLp = fun n => if n = 1 then 1 else 0 := by
  apply tiltSeries_unique (g := fun t => ∫ y, y * shiftLikelihood t y ∂standardG)
    (normalCoeff_transform standardG_memLp)
  intro t
  have e : (∫ y, y * shiftLikelihood t y ∂standardG) = t := by
    simp_rw [mul_comm _ (shiftLikelihood _ _)]
    rw [shiftLikelihood_integral t (f := fun y => y) measurable_id,
      integral_add (standardG_memLp.integrable (by norm_num)) (integrable_const _),
      integral_id_gaussianReal,integral_const,probReal_univ,one_smul,zero_add]
  rw [e]
  apply (hasSum_ite_eq 1 t).congr_fun
  intro n
  by_cases h : n = 1 <;> simp [h,tiltSeriesTerm]

theorem normalCoeff_one (hf : MemLp f 2 standardG) :
    normalCoeff hf 1 = ∫ y, y * f y ∂standardG := by
  have h := normalCoeff_pair standardG_memLp hf
  rw [normalCoeff_id] at h
  simp only [ite_mul,one_mul,zero_mul] at h
  apply HasSum.unique _ h
  simpa using
    (hasSum_single (f := fun n => if n = 1 then normalCoeff hf n else 0) 1
      (fun _ hn => by simp [hn]))

end
end V8.RealModel
