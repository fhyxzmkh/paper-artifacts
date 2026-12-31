import V8Math.ProxySum
import V8Math.BayesRank

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Classical
variable {I : Type} [Fintype I] {P : Measure ℝ} [IsProbabilityMeasure P]
    {f g : ℝ → ℝ} {i j : I}

def proxyLeaf {T : Type} (i : T) (f : ℝ → ℝ) (j : T) (x : ℝ) :=
  if j = i then f x else 1

theorem proxy_prod (i : I) (f : ℝ → ℝ) (x : I → ℝ) :
    (∏ j, proxyLeaf i f j (x j)) = f (x i) := by
  simp [proxyLeaf]

theorem proxy_eval (P : Measure ℝ) [IsProbabilityMeasure P] (mf : Measurable f) (i : I) :
    (∫ x, f (x i) ∂repetitions I P) = ∫ x, f x ∂P := by
  exact (preserved_integral (measurePreserving_eval (fun _ : I => P) i) mf).symm

theorem proxy_lp (hf : MemLp f 2 P) (i : I) :
    MemLp (fun x => f (x i)) 2 (repetitions I P) :=
  hf.comp_measurePreserving (measurePreserving_eval (fun _ : I => P) i)

theorem proxy_prod2 (P : Measure ℝ) [IsProbabilityMeasure P] (f g : ℝ → ℝ) (h : i ≠ j) :
    (∫ x, f (x i)*g (x j) ∂repetitions I P) = (∫ x, f x ∂P)*(∫ x, g x ∂P) := by
  have he (a : I) : (∫ t, proxyLeaf i f a t * proxyLeaf j g a t ∂P) =
      (if a = i then ∫ t, f t ∂P else 1)*(if a = j then ∫ t, g t ∂P else 1) := by
    by_cases ha : a = i
    · subst a; simp [proxyLeaf,h]
    by_cases hb : a = j
    · subst a; simp [proxyLeaf,h.symm]
    simp [proxyLeaf,ha,hb]
  have hh := integral_fintype_prod_eq_prod (μ := fun _ : I => P)
    (fun a t => proxyLeaf i f a t*proxyLeaf j g a t)
  simp only [Finset.prod_mul_distrib,proxy_prod,he] at hh
  simpa using! hh

theorem proxy_prod_lp (hf : MemLp f 2 P) (hg : MemLp g 2 P) (mf : Measurable f) (mg : Measurable g)
    (h : i ≠ j) : MemLp (fun x => f (x i)*g (x j)) 2 (repetitions I P) := by
  have mi := mf.comp (measurable_pi_apply i (X := fun _ : I => ℝ))
  have mj := mg.comp (measurable_pi_apply j (X := fun _ : I => ℝ))
  apply (memLp_two_iff_integrable_sq (mi.mul mj).aestronglyMeasurable).mpr
  have hh := iIndepFun_pi (μ := fun _ : I => P) (X := fun _ => fun x => x)
    (fun _ => measurable_id'.aemeasurable)
  have hk := (hh.indepFun h).comp (mf.pow_const (2:ℕ)) (mg.pow_const (2:ℕ))
  simp only [Pi.mul_apply,mul_pow,Function.comp_def]
  exact hk.integrable_mul (proxy_lp hf i).integrable_sq (proxy_lp hg j).integrable_sq

end
end V8.RealModel
