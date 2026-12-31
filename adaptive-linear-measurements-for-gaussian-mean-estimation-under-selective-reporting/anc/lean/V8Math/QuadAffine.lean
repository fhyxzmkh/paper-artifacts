import V8Math.MillReplacement

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def quadMom (j : ℕ) (a b i k l : ℝ) :=
  if j = 1 then a*k+b*i else a^2*l+2*a*b*k+b^2*i

def quadTail (j : ℕ) (a b x : ℝ) :=
  quadMom j a b (Q x) (phi x) (Q x+x*phi x)

def quadFull (j : ℕ) (a b : ℝ) := quadMom j a b 1 0 1

def quadSpan (j : ℕ) (a b x y : ℝ) := quadTail j a b x - quadTail j a b y

variable {j : ℕ}

theorem quad_affine_lp (a b : ℝ) : MemLp (fun x => a*x+b) 2 standardG :=
  (standardG_memLp.const_mul a).add (memLp_const b)

theorem quad_affine_int (hj : j = 1 ∨ j = 2) (a b : ℝ) :
    Integrable (fun x => (a*x+b)^j) standardG := by
  rcases hj with h|h <;> subst j
  · simp only [pow_one]
    exact (quad_affine_lp a b).integrable (by norm_num)
  exact (quad_affine_lp a b).integrable_sq

theorem quad_affine (hj : j = 1 ∨ j = 2) (a b : ℝ) (S : Set ℝ) :
    (∫ x in S, (a*x+b)^j ∂standardG) = quadMom j a b (standardG.real S)
      (∫ x in S, x ∂standardG) (∫ x in S, x^2 ∂standardG) := by
  have h1 := (standardG_memLp.integrable (by norm_num)).integrableOn (s := S)
  have h2 := standardG_memLp.integrable_sq.integrableOn (s := S)
  rcases hj with h|h <;> subst j
  · simp only [pow_one,quadMom,ite_true]
    rw [integral_add (h1.const_mul a) (integrable_const b),integral_const_mul,
      setIntegral_const,smul_eq_mul,mul_comm b]
  simp_rw [show ∀ x : ℝ, (a*x+b)^2=a^2*x^2+2*a*b*x+b^2 from fun x => by ring]
  have hm : IntegrableOn (fun x => a^2*x^2+2*a*b*x) S standardG :=
    (h2.const_mul _).add (h1.const_mul _)
  rw [integral_add hm (integrable_const _),
    integral_add (h2.const_mul _) (h1.const_mul _),integral_const_mul,integral_const_mul,
    setIntegral_const,smul_eq_mul,mul_comm _ (b^2)]
  rfl

theorem quad_tail (hj : j = 1 ∨ j = 2) (a b x : ℝ) :
    (∫ y in Ioi x, (a*y+b)^j ∂standardG) = quadTail j a b x := by
  rw [quad_affine hj,real_tail,sub_zero,standard_upper_first,standard_upper_second]; rfl

theorem quad_full (hj : j = 1 ∨ j = 2) (a b : ℝ) :
    (∫ y, (a*y+b)^j ∂standardG) = quadFull j a b := by
  have h := quad_affine hj a b univ
  simp only [Measure.restrict_univ,probReal_univ,standardG_second] at h
  have he : (∫ y, y ∂standardG) = 0 := by
    simp [standardG]
  rwa [he] at h

end
end V8.RealModel
