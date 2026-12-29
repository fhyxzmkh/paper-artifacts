import PairLaw
open Matrix MeasureTheory ProbabilityTheory Finset Real
namespace Polar
noncomputable section
variable {I : Type*} [Fintype I] [DecidableEq I]
local notation "Mat" => Matrix I I ℝ

open scoped ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "γ" => stdGaussian E

local notation "Γ" => Measure.prod (stdGaussian E) (stdGaussian E)
open InnerProductSpace

/-- Quadratic-form bound on the mean square, tested on all Gram matrices. -/
def varCap (H : E →ₗ[ℝ] Mat) : Prop :=
  ∀ W : Mat, (∫ y, ((Wᵀ*W)*(H y)^2).trace ∂γ) ≤ 2*(Wᵀ*W).trace

lemma cross_mean (H : E →ₗ[ℝ] Mat) (sym : ∀ x, (H x)ᵀ=H x) (cap : varCap H)
    (j : ℕ) : (∫ z : E × E, (H z.1 ^ (2*j) * H z.2 ^ 2).trace ∂Γ) ≤
        2 * powerMean H (2*j) := by
  have h := pair_int H (2*j) 2
  rw [integral_prod _ h,powerMean,← integral_const_mul]
  refine integral_mono h.integral_prod_left ((trace_int H _).const_mul _) ?_
  intro x
  have hh := cap (H x ^ j)
  simp only [transpose_pow,sym,← sq,← pow_mul] at hh
  simpa only [mul_comm j 2] using hh

lemma moment_step (H : E →ₗ[ℝ] Mat) (sym : ∀ x, (H x)ᵀ=H x) (cap : varCap H)
    (k j : ℕ) (c : ℝ) (hc : 0 ≤ c)
    (step : ∀ A B : Mat, Aᵀ=A → Bᵀ=B →
      ((A+B)^k).trace + ((A-B)^k).trace ≤
      2*((A^k).trace + (B^k).trace) + c*((A^(2*j)*B^2).trace+(B^(2*j)*A^2).trace)) :
    2 * (√2)^k * powerMean H k ≤ 4*powerMean H k + c*(4*powerMean H (2*j)) := by
  have a := sum_power H 1 (by norm_num) k
  have b := sum_power H (-1) (by norm_num) k
  simp only [one_smul,neg_smul,← sub_eq_add_neg] at a b
  let f (x : E) := (H x ^ k).trace
  let g (z : E × E) := (H z.1 ^ (2*j) * H z.2 ^ 2).trace
  have fi : Integrable f γ := trace_int H k
  have x : Integrable (fun z : E × E => f z.1) Γ := fi.comp_fst _
  have y : Integrable (fun z : E × E => f z.2) Γ := fi.comp_snd _
  have u : Integrable g Γ := pair_int H _ _
  have v : Integrable (fun z : E × E => g z.swap) Γ := by
    simpa only [g,Prod.fst_swap,Prod.snd_swap,trace_mul_comm (H _ ^ 2)] using pair_int H 2 (2*j)
  have h := integral_mono (a.1.add b.1)
    (((x.add y).const_mul 2).add ((u.add v).const_mul c))
    (fun z => step _ _ (sym z.1) (sym z.2))
  simp only [Pi.add_apply] at h
  erw [integral_add a.1 b.1,a.2,b.2, integral_add ((x.add y).const_mul 2) ((u.add v).const_mul c),
    integral_const_mul,integral_const_mul,integral_add x y,integral_add u v,
    integral_prod_swap g] at h
  have px : (∫ z : E × E, f z.1 ∂Γ) = powerMean H k := by
    rw [integral_prod _ x];simp [f,powerMean]
  have py : (∫ z : E × E, f z.2 ∂Γ) = powerMean H k := by
    rw [integral_prod _ y];simp [f,powerMean]
  rw [px,py] at h
  have hb : (∫ z, g z ∂Γ) ≤ 2*powerMean H (2*j) := cross_mean H sym cap j
  linarith only [h,mul_le_mul_of_nonneg_left hb hc]

theorem gaussian_six (H : E →ₗ[ℝ] Mat) (sym : ∀ x, (H x)ᵀ=H x) (cap : varCap H) :
    powerMean H 6 ≤ 120 * (Fintype.card I : ℝ) := by
  have h2 := cap 1
  simp only [transpose_one, Matrix.one_mul,trace_one] at h2
  change powerMean H 2 ≤ _ at h2
  have h4 := moment_step H sym cap 4 1 6 (by norm_num) (fun A B => pair_four A B)
  have h6 := moment_step H sym cap 6 2 30 (by norm_num) (fun A B => pair_six A B)
  have t4 : (√2)^4 = 4 := by rw [pow_mul (√2) 2 2,sq_sqrt (by norm_num)];norm_num
  have t6 : (√2)^6 = 8 := by rw [pow_mul (√2) 2 3,sq_sqrt (by norm_num)];norm_num
  rw [t4] at h4
  rw [t6] at h6
  norm_num at h4 h6
  linarith

end
end Polar

#print axioms Polar.cross_mean
#print axioms Polar.moment_step
#print axioms Polar.gaussian_six
