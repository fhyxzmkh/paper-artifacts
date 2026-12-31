import V8Math.ComplexGaussian
import V8Math.MomentOrder

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped ComplexConjugate

def complexShift (z : ℂ) (x : ℝ) := Complex.exp (z*x-z^2/2)

theorem complexShift_lp (z : ℂ) : MemLp (complexShift z) 2 standardG := by
  have h : MemLp (fun y => Real.exp |z.re*y| * Real.exp (-(z^2/2).re)) 2 standardG :=
    (gaussian_exp_abs_lp z.re).mul_const _
  apply h.mono' (by unfold complexShift; fun_prop)
  exact ae_of_all _ fun y => by
    rw [complexShift,Complex.norm_exp,← Real.exp_add,Complex.sub_re,Complex.mul_re,
      Complex.ofReal_re,Complex.ofReal_im,mul_zero,sub_zero,sub_eq_add_neg]
    exact Real.exp_le_exp.mpr (add_le_add (le_abs_self _) le_rfl)

theorem complexShift_inner (z w : ℂ) :
    (∫ y, inner ℂ (complexShift z y) (complexShift w y) ∂standardG) =
      Complex.exp (conj z * w) := by
  have he (y : ℝ) : inner ℂ (complexShift z y) (complexShift w y) =
      Complex.exp (-(w^2+(conj z)^2)/2) * Complex.exp ((w+conj z)*y) := by
    simp only [complexShift,RCLike.inner_apply,← Complex.exp_conj,map_sub,map_mul,
      Complex.conj_ofReal,map_div₀,map_ofNat,map_pow,← Complex.exp_add]
    congr 1
    ring
  simp_rw [he]
  rw [integral_const_mul,complex_exp_moment,← Complex.exp_add]
  congr 1
  ring

theorem complexShift_real (t y : ℝ) :
    complexShift (t:ℂ) y = (shiftLikelihood t y : ℂ) := by
  simp [complexShift,shiftLikelihood,Complex.ofReal_exp]

theorem complexShift_conj (z : ℂ) (y : ℝ) : conj (complexShift z y) = complexShift (conj z) y := by
  simp only [complexShift,← Complex.exp_conj,map_sub,map_mul,
    Complex.conj_ofReal,map_div₀,map_ofNat,map_pow]

theorem gaussian_complex_product_lp {ι X : Type} [Fintype ι] [MeasurableSpace X] {P : Measure X}
    [IsProbabilityMeasure P] {f : ι → X → ℂ} (h : ∀ i, MemLp (f i) 2 P) :
    MemLp (fun y => ∏ i, f i (y i)) 2 (Measure.pi (fun _ : ι => P)) := by
  have hm := (Integrable.fintype_prod (μ := fun _ : ι => P)
    (f := f) (fun i => (h i).integrable (by norm_num))).aestronglyMeasurable
  apply (memLp_norm_iff hm).mp
  apply (memLp_two_iff_integrable_sq hm.norm).mpr
  simp only [norm_prod,← Finset.prod_pow]
  exact Integrable.fintype_prod (μ := fun _ : ι => P) (f := fun i x => ‖f i x‖^2)
    (fun i => (h i).norm.integrable_sq)

end
end V8.RealModel
