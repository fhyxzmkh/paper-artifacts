import V8Math.ConditionalSquare
import V8Math.IndependentSum
import V8Math.SignVariance
import Mathlib.Probability.Moments.Variance

open MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel.Readout12
noncomputable section

/-- Adding a fresh, conditionally centered perturbation adds at most its conditional second moment.
    The orientated product keeps the prior record in the first component. -/
theorem conditional_add_fresh_noise {X Y : Type} [MeasurableSpace X] [MeasurableSpace Y]
    {P : Measure X} {Q : Measure Y} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {f : X → ℝ} {z : X × Y → ℝ} {v : ℝ}
    (mf : Measurable f) (mz : Measurable z)
    (hf : Integrable (fun x => f x ^ 2) P)
    (hz : ∀ x, MemLp (fun y => z (x,y)) 2 Q)
    (hmean : ∀ x, (∫ y, z (x,y) ∂Q) = 0)
    (hvariance : ∀ x, (∫ y, z (x,y)^2 ∂Q) ≤ v) :
    Integrable (fun p => (f p.1 + z p)^2) (P.prod Q) ∧
      (∫ p, (f p.1 + z p)^2 ∂P.prod Q) ≤ (∫ x, f x^2 ∂P) + v := by
  have hle (x : X) : (∫ y, (f x + z (x,y))^2 ∂Q) ≤ f x ^ 2 + v := by
    let g := fun y => z (x,y)
    have he : (∫ y, (f x + g y)^2 ∂Q) = f x ^ 2 + ∫ y, g y ^ 2 ∂Q := by
      have hfx : MemLp (fun _ : Y => f x) 2 Q := memLp_const (f x)
      rw [mean_sq_sum hfx (hz x)]
      rw [integral_const, probReal_univ, one_smul, integral_const_mul]
      change (f x)^2 + (∫ y, g y ^ 2 ∂Q) + 2*(f x*(∫ y, z (x,y) ∂Q)) = _
      simp [hmean x]
    exact he.trans_le (add_le_add le_rfl (hvariance x))
  obtain ⟨hi, hu⟩ := conditional_square_upper (P := P) (Q := Q) (L := fun p : X × Y => f p.1 + z p) (g := fun x => f x^2 + v)
    ((mf.comp measurable_fst).add mz) (fun x => (memLp_const (f x)).add (hz x))
    (hf.add (integrable_const v)) hle
  refine ⟨hi, ?_⟩
  simpa only [integral_add hf (integrable_const v), integral_const, probReal_univ, one_smul]
    using hu

private theorem second_eq_mean_sq_add_variance {X : Type*} [MeasurableSpace X]
    {P : Measure X} [IsProbabilityMeasure P] {f : X → ℝ} (hf : MemLp f 2 P) :
    (∫ x, f x ^ 2 ∂P) = (∫ x, f x ∂P)^2 + variance f P := by
  have h : variance f P = (∫ x, f x ^ 2 ∂P) - (∫ x, f x ∂P)^2 := by
    simpa only [Pi.pow_apply] using variance_eq_sub hf
  exact (sub_eq_iff_eq_add.mp h.symm).trans (add_comm _ _)

private theorem sum_copies_mean {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (f : Fin m → Ω → ℝ)
    (mf : ∀ j, Measurable (f j)) (hf : ∀ j, MemLp (f j) 2 P) :
    (∫ u : Fin m → Ω, ∑ j, f j (u j) ∂copies P m) = ∑ j, ∫ x, f j x ∂P := by
  have hi (j : Fin m) : Integrable (fun u : Fin m → Ω => f j (u j)) (copies P m) :=
    (copy_lp (hf j) j).integrable one_le_two
  calc
    _ = ∑ j, ∫ u : Fin m → Ω, f j (u j) ∂copies P m :=
      integral_finsetSum (μ := copies P m) (f := fun j (u : Fin m → Ω) => f j (u j))
        Finset.univ (fun j _ => hi j)
    _ = _ := Finset.sum_congr rfl (fun j _ => copy_mean P (mf j) j)

private theorem sum_copies_variance {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (f : Fin m → Ω → ℝ)
    (hf : ∀ j, MemLp (f j) 2 P) :
    variance (fun u : Fin m → Ω => ∑ j, f j (u j)) (copies P m) =
      ∑ j, variance (f j) P := by
  have he : (fun u : Fin m → Ω => ∑ j, f j (u j)) =
      ∑ j, fun u : Fin m → Ω => f j (u j) := by
    funext u
    simp only [Finset.sum_apply]
  have hv := @variance_sum_pi (Fin m) inferInstance (fun _ => Ω)
    (fun _ => ‹MeasurableSpace Ω›) (fun _ => P) (fun _ => ‹IsProbabilityMeasure P›) f hf
  rw [he]
  exact hv

/-- Independent, possibly heterogeneous bounded contributions have additive variance.
    This equality keeps the square of their total mean, including the deterministic residual. -/
theorem independent_sum_second {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {m : ℕ} (a : ℝ) (f : Fin m → Ω → ℝ)
    (mf : ∀ j, Measurable (f j)) (hf : ∀ j, MemLp (f j) 2 P) :
    MemLp (fun u : Fin m → Ω => a + ∑ j, f j (u j)) 2 (copies P m) ∧
      (∫ u, (a + ∑ j, f j (u j))^2 ∂copies P m) =
        (a + ∑ j, ∫ x, f j x ∂P)^2 + ∑ j, variance (f j) P := by
  let s : (Fin m → Ω) → ℝ := fun u => ∑ j, f j (u j)
  have hs : MemLp s 2 (copies P m) :=
    memLp_finsetSum (μ := copies P m) (f := fun j (u : Fin m → Ω) => f j (u j))
      Finset.univ (fun j _ => copy_lp (hf j) j)
  have ha : MemLp (fun _ : Fin m → Ω => a) 2 (copies P m) := memLp_const a
  have hg : MemLp (fun u : Fin m → Ω => a + s u) 2 (copies P m) := ha.add hs
  refine ⟨hg, ?_⟩
  have hmean : (∫ u, a + s u ∂copies P m) = a + ∑ j, ∫ x, f j x ∂P := by
    rw [integral_add (ha.integrable one_le_two) (hs.integrable one_le_two),
      integral_const, probReal_univ, one_smul]
    exact congrArg (fun v : ℝ => a + v) (sum_copies_mean f mf hf)
  have hvar : variance (fun u => a + s u) (copies P m) = ∑ j, variance (f j) P :=
    (variance_const_add hs.aestronglyMeasurable a).trans (sum_copies_variance f hf)
  calc
    _ = (∫ u, a + s u ∂copies P m)^2 + variance (fun u => a + s u) (copies P m) :=
      second_eq_mean_sq_add_variance hg
    _ = _ := congrArg₂ (fun x v : ℝ => x^2 + v) hmean hvar

end
end V8.RealModel.Readout12
