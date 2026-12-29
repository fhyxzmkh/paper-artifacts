import PairLaw
import Chain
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

theorem fourth_linear (L : E →L[ℝ] ℝ) :
    expectG E (gvar L ^ 4) = 3 * expectG E (gvar L ^ 2) ^ 2 := by
  let f (x : E) := L x ^ 4
  let g (x : E) := L x ^ 2
  have fi : Integrable f γ := mom_int ((moments E).pow_mem (gvar L).property 4)
  have gi : Integrable g γ := mom_int ((moments E).pow_mem (gvar L).property 2)
  have mf : Measurable f := by unfold f; fun_prop
  have h (s : ℝ) (hs : s^2 = 1) :
      Integrable (fun z : E × E => f (z.1 + s • z.2)) Γ ∧
      (∫ z : E × E, f (z.1+s • z.2) ∂Γ) = 4 * ∫ x, f x ∂γ := by
    have h4 : (√2)^4 = 4 := by rw [pow_mul (√2) 2 2,sq_sqrt (by norm_num)];norm_num
    have sc (x : E) : f (√2 • x) = 4*f x := by simp [f,mul_pow,h4]
    rw [← integral_map (by fun_prop) mf.aestronglyMeasurable,gaussian_two s hs,
      integral_map (by fun_prop) mf.aestronglyMeasurable]
    refine ⟨?_,by simp only [sc,integral_const_mul]⟩
    change Integrable (f ∘ (fun z : E × E => z.1 + s • z.2)) Γ
    rw [← integrable_map_measure mf.aestronglyMeasurable (by fun_prop),
      gaussian_two s hs,integrable_map_measure mf.aestronglyMeasurable (by fun_prop)]
    simpa only [Function.comp_def,sc] using fi.const_mul 4
  have a := h 1 (by norm_num)
  have b := h (-1) (by norm_num)
  let r (z : E × E) := g z.1 * g z.2
  have t (z : E × E) :
      f (z.1+(1:ℝ) • z.2)+f (z.1+(-1:ℝ) • z.2) =
      2*(f z.1 + f z.2)+12*r z := by simp [r,f,g];ring
  have hx : Integrable (fun z : E × E => f z.1) Γ := fi.comp_fst _
  have hy : Integrable (fun z : E × E => f z.2) Γ := fi.comp_snd _
  have px : (∫ z : E × E, f z.1 ∂Γ) = ∫ x, f x ∂γ := by rw [integral_prod _ hx];simp
  have py : (∫ z : E × E, f z.2 ∂Γ) = ∫ x, f x ∂γ := by rw [integral_prod _ hy];simp
  have eq := integral_add a.1 b.1
  simp_rw [t] at eq
  erw [a.2,b.2,integral_add ((hx.add hy).const_mul 2) ((gi.mul_prod gi).const_mul 12),
    integral_const_mul,integral_const_mul,integral_add hx hy,px,py,integral_prod_mul g g] at eq
  change (∫ x, f x ∂γ) = 3*(∫ x, g x ∂γ)^2
  linarith

def centeredLinear (X : moments E) := ∃ L : E →L[ℝ] ℝ, X = gvar L

omit [DecidableEq I] in
theorem actual_gram (T : I → I → E →L[ℝ] ℝ)
    {p z : ℝ} (hp : 0 < p) (dim : (Fintype.card I : ℝ)=p)
    (cov : covEnergy (expectG E) (fun i j => gvar (T i j)) ≤ p*z) :
    (mass (expectG E) (fun i j => gvar (T i j)) / p)^2 ≤
    gramVar (expectG E) (fun i j => gvar (T i j)) / p + z := by
  apply normalized_gram (expectG E) centeredLinear _ _ _ _ (fun i j => ⟨T i j,rfl⟩) hp dim cov
  · rintro _ _ ⟨L,rfl⟩ ⟨M,rfl⟩; exact ⟨L+M,rfl⟩
  · rintro _ _ ⟨L,rfl⟩ ⟨M,rfl⟩; exact ⟨L-M,rfl⟩
  · rintro _ ⟨L,rfl⟩;exact fourth_linear L

end
end Polar

#print axioms Polar.fourth_linear
#print axioms Polar.actual_gram
