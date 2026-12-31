import V8Math.ComplexShift

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped ComplexConjugate

variable {ι : Type} [Fintype ι]

abbrev ComplexL2 (ι : Type) [Fintype ι] := Lp ℂ 2 (gaussianRows ι)
def complexRows (ι : Type) [Fintype ι] := Measure.pi (fun _ : ι => complexG)
instance complexRows_probability (ι : Type) [Fintype ι] : IsProbabilityMeasure (complexRows ι) :=
  by unfold complexRows; infer_instance

abbrev FockL2 (ι : Type) [Fintype ι] := Lp ℂ 2 (complexRows ι)

def shiftProduct (z : ι → ℂ) (y : ι → ℝ) := ∏ i, complexShift (z i) (y i)

theorem shiftProduct_lp (z : ι → ℂ) : MemLp (shiftProduct z) 2 (gaussianRows ι) :=
  gaussian_complex_product_lp (f := fun i => complexShift (z i)) (fun _ => complexShift_lp _)

def complexVector (z : ι → ℂ) : ComplexL2 ι := (shiftProduct_lp z).toLp _

def complexRowTilt (t : ι → ℝ) := complexVector (fun i => (t i:ℂ))

def planeExponential (t : ι → ℝ) (z : ι → ℂ) := ∏ i, Complex.exp (t i*z i)

theorem planeExponential_lp (t : ι → ℝ) : MemLp (planeExponential t) 2 (complexRows ι) :=
  gaussian_complex_product_lp (f := fun i z => Complex.exp (t i*z)) (fun _ => complexG_lp _)

def fockExponential (t : ι → ℝ) : FockL2 ι := (planeExponential_lp t).toLp _

theorem complexRowTilt_ae (t : ι → ℝ) :
    (fun y => complexRowTilt t y) =ᵐ[gaussianRows ι] fun y => (rowWeight t y : ℂ) := by
  filter_upwards [(shiftProduct_lp (fun i => (t i:ℂ))).coeFn_toLp] with y hy
  simp only [complexRowTilt,complexVector,hy,shiftProduct,complexShift_real,rowWeight_product,
    Complex.ofReal_prod]

theorem complex_inner_product {s t : ι → ℂ} :
    inner ℂ (∏ i, s i) (∏ i, t i) = ∏ i, inner ℂ (s i) (t i) := by
  simp only [RCLike.inner_apply,map_prod,Finset.prod_mul_distrib]

theorem complexVector_inner (s t : ι → ℂ) :
    inner ℂ (complexVector s) (complexVector t) = ∏ i, Complex.exp (conj (s i) * t i) := by
  have he := integral_fintype_prod_eq_prod (μ := fun _ : ι => standardG)
    (fun i y => inner ℂ (complexShift (s i) y) (complexShift (t i) y))
  simp_rw [complexShift_inner] at he
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [(shiftProduct_lp s).coeFn_toLp,(shiftProduct_lp t).coeFn_toLp] with y hs ht
  simp only [complexVector,hs,ht,shiftProduct,complex_inner_product]

theorem fockExponential_inner (s t : ι → ℝ) :
    inner ℂ (fockExponential s) (fockExponential t) = ∏ i, (Real.exp (s i*t i):ℂ) := by
  have he := integral_fintype_prod_eq_prod (μ := fun _ : ι => complexG)
    (fun i z => inner ℂ (Complex.exp (s i*z)) (Complex.exp (t i*z)))
  simp_rw [complexG_pair] at he
  rw [L2.inner_def]
  refine Eq.trans (integral_congr_ae ?_) he
  filter_upwards [(planeExponential_lp s).coeFn_toLp,(planeExponential_lp t).coeFn_toLp]
    with z hs ht
  simp only [fockExponential,hs,ht,planeExponential,complex_inner_product]

theorem fock_kernel (s t : ι → ℝ) :
    inner ℂ (complexRowTilt s) (complexRowTilt t) =
      inner ℂ (fockExponential s) (fockExponential t) := by
  rw [complexRowTilt,complexRowTilt,complexVector_inner,fockExponential_inner]
  simp only [Complex.conj_ofReal,Complex.ofReal_exp,Complex.ofReal_mul]

end
end V8.RealModel
