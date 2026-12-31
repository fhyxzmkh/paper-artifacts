import Mathlib.Probability.Independence.Integration
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.NormNum

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {n : ℕ} {Y : Fin n → Ω → ℝ}

/-- Number of reports strictly above t. -/
def hits (Y : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) : ℕ :=
  ∑ i, if t < Y i ω then 1 else 0

def prob (P : Measure Ω) (Y : Fin n → Ω → ℝ) (t : ℝ) (i : Fin n) :=
  P.real {ω | t < Y i ω}

def rate (P : Measure Ω) (Y : Fin n → Ω → ℝ) (t : ℝ) := ∑ i, prob P Y t i

theorem measurable_hits (mY : ∀ i, Measurable (Y i)) (t : ℝ) : Measurable (hits Y t) :=
  Finset.measurable_fun_sum (f:=fun i ω => if t < Y i ω then (1:ℕ) else 0)
    Finset.univ fun i _ => Measurable.ite (measurableSet_lt measurable_const (mY i))
      measurable_const measurable_const

omit [MeasurableSpace Ω] in
theorem hits_bound (Y : Fin n → Ω → ℝ) (t : ℝ) (ω : Ω) : hits Y t ω ≤ n := by
  calc
    _ ≤ ∑ _i : Fin n, (1:ℕ) := Finset.sum_le_sum (fun i _ => by split <;> simp)
    _ = n := by simp

theorem test_integrable (P : Measure Ω) [IsProbabilityMeasure P]
    (mY : ∀ i, Measurable (Y i)) (t : ℝ) (f : ℕ → ℝ) :
    Integrable (fun ω => f (hits Y t ω)) P := by
  have mf : Measurable f := Measurable.of_discrete
  obtain ⟨M,hM⟩ := ((Set.finite_Iic n).image (fun k => ‖f k‖)).bddAbove
  apply Integrable.of_bound (mf.comp (measurable_hits mY t)).aestronglyMeasurable M
  exact ae_of_all _ fun ω => hM ⟨_,hits_bound Y t ω,rfl⟩

theorem mean_hits (P : Measure Ω) [IsProbabilityMeasure P]
    (mY : ∀ i, Measurable (Y i)) (t : ℝ) :
    (∫ ω, (hits Y t ω : ℝ) ∂P) = rate P Y t := by
  let A (i : Fin n) := {ω | t < Y i ω}
  have mA (i) : MeasurableSet (A i) := measurableSet_lt measurable_const (mY i)
  have e (ω) : (hits Y t ω : ℝ) = ∑ i, (A i).indicator (1 : Ω → ℝ) ω := by
    simp [hits,A,Set.indicator]
  simp_rw [e]
  rw [integral_finsetSum (f:=fun i => (A i).indicator (1 : Ω → ℝ)) Finset.univ (fun i _ => (integrable_const (1:ℝ)).indicator (mA i))]
  exact Finset.sum_congr rfl (fun i _ => integral_indicator_one (mA i))

/-- A Poisson upper envelope for the exact Poisson-binomial pgf. -/
theorem pgf (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y P)
    (t z : ℝ) (hz : 0 ≤ z) :
    (∫ ω, z ^ hits Y t ω ∂P) ≤ Real.exp (rate P Y t * (z-1)) := by
  let g (x : ℝ) := if t < x then z else 1
  have mg : Measurable g := Measurable.ite (measurableSet_lt measurable_const measurable_id)
    measurable_const measurable_const
  have e (ω) : z ^ hits Y t ω = ∏ i, g (Y i ω) := by
    unfold hits
    rw [← Finset.prod_pow_eq_pow_sum]
    apply Finset.prod_congr rfl
    intro i _
    unfold g; split <;> simp
  simp_rw [e]
  rw [ind.integral_fun_prod_comp (f:=fun _ => g) (fun i => (mY i).aemeasurable)
    (fun _ => mg.aestronglyMeasurable),rate,Finset.sum_mul,Real.exp_sum]
  apply Finset.prod_le_prod₀
  · intro i _
    exact integral_nonneg (fun ω => by unfold g; split <;> simp [hz])
  intro i _
  have ma : MeasurableSet {ω | t < Y i ω} := measurableSet_lt measurable_const (mY i)
  have d (ω) : g (Y i ω) = {ω | t < Y i ω}.indicator (fun _ => z-1) ω + 1 := by
    simp [g,Set.indicator]; split <;> ring
  simp_rw [d]
  rw [integral_add ((integrable_const _).indicator ma) (integrable_const _),
    integral_indicator ma,setIntegral_const,integral_const]
  simpa [prob,smul_eq_mul] using Real.add_one_le_exp (prob P Y t i * (z-1))

private theorem pow_integral (k : ℕ) :
    (∫ z in Ioc (0:ℝ) 1, z^k) = 1/((k:ℝ)+1) := by
  rw [← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp

private theorem exponential_integral (L : ℝ) :
    L * (∫ z in Ioc (0:ℝ) 1, Real.exp (L*(z-1))) ≤ 1 := by
  have hd (x : ℝ) : HasDerivAt (fun z => Real.exp (L*(z-1))) (L*Real.exp (L*(x-1))) x := by
    simpa [mul_comm] using (((hasDerivAt_id' x).sub_const 1).const_mul L).exp
  rw [← integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,
    intervalIntegral.integral_eq_sub_of_hasDerivAt
      (f':=fun z => L*Real.exp (L*(z-1))) (fun x _ => hd x)
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
  simp only [sub_self,mul_zero,Real.exp_zero]
  exact sub_le_self _ (Real.exp_pos _).le

/-- Fubini on the unit interval gives the reciprocal moment, including C = 0. -/
theorem reciprocal_hits (mY : ∀ i, Measurable (Y i)) (ind : iIndepFun Y P)
    (t : ℝ) : rate P Y t * (∫ ω, 1 / ((hits Y t ω : ℝ)+1) ∂P) ≤ 1 := by
  let ν := (volume : Measure ℝ).restrict (Ioc 0 1)
  have hf : Integrable (Function.uncurry (fun ω (z : ℝ) => z^hits Y t ω)) (P.prod ν) := by
    have hm := (measurable_snd (α:=Ω) (β:=ℝ)).pow ((measurable_hits mY t).comp measurable_fst)
    apply Integrable.of_bound hm.aestronglyMeasurable 1
    have hz : ∀ᵐ p ∂P.prod ν, p.2 ∈ Ioc (0:ℝ) 1 :=
      Measure.quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_Ioc)
    filter_upwards [hz] with p hp
    change ‖p.2 ^ hits Y t p.1‖ ≤ 1
    rw [Real.norm_eq_abs,abs_of_nonneg (pow_nonneg hp.1.le _)]
    exact pow_le_one₀ hp.1.le hp.2
  have hn : 0 ≤ rate P Y t :=
    Finset.sum_nonneg (fun _ _ => measureReal_nonneg)
  have hx : IntegrableOn (fun z => Real.exp (rate P Y t * (z-1))) (Ioc (0:ℝ) 1) :=
    (Continuous.integrableOn_Icc (by fun_prop)).mono_set Ioc_subset_Icc_self
  simp_rw [← pow_integral]
  rw [integral_integral_swap hf]
  apply le_trans _ (exponential_integral (rate P Y t))
  apply mul_le_mul_of_nonneg_left _ hn
  exact setIntegral_mono_on hf.integral_prod_right hx measurableSet_Ioc
    (fun z hz => pgf mY ind t z hz.1.le)

end
end V8.RealModel
