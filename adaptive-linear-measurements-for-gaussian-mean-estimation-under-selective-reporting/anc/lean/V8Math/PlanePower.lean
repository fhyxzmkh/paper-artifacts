import V8Math.PlaneDensity
import V8Math.TransformAnalytic

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

def capEntire (f : ℝ → ℂ) (z : ℂ) := 1 + scalarTransform f z
def planeMass (F : ℂ → ℂ) (q : ℝ) (z : ℂ) := ‖F z‖^(2*q) * planeDensity q z
def planeBase (F : ℂ → ℂ) (z : ℂ) := ‖F z‖^2 * Real.exp (-‖z‖^2)

variable {f : ℝ → ℂ} {F : ℂ → ℂ} {q : ℝ}

theorem capEntire_differentiable (hf : MemLp f 2 standardG) :
    Differentiable ℂ (capEntire f) :=
  differentiable_const _ |>.add (scalarTransform_differentiable hf)

theorem capEntire_zero (hm : (∫ y, f y ∂standardG) = 0) : capEntire f 0 = 1 := by
  rw [capEntire,scalarTransform_zero,hm,add_zero]

theorem planeBase_nonneg (F : ℂ → ℂ) (z : ℂ) : 0 ≤ planeBase F z :=
  mul_nonneg (sq_nonneg _) (Real.exp_pos _).le

theorem planeMass_eq (F : ℂ → ℂ) (q : ℝ) (z : ℂ) :
    planeMass F q z = (q/π)*(planeBase F z)^q := by
  rw [planeMass,planeDensity,planeBase, Real.mul_rpow (sq_nonneg _) (Real.exp_pos _).le,
    ← Real.rpow_natCast_mul (norm_nonneg _), ← Real.exp_mul]
  rw [Nat.cast_ofNat,show -q*‖z‖^2 = -‖z‖^2*q by ring,mul_left_comm]

theorem planeMass_of_integer (k : ℕ) (hk : 0 < k) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) : Integrable (planeMass (capEntire f) k) volume := by
  have hpos : 0 < capPhi f k := by
    have h := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero _ _
      (powerTail_orthogonal k hf hm)
    simp only [← sq,unitFock_norm] at h
    rw [integerPower_energy k hf,h]
    positivity
  have hi : Integrable (fun z => ‖capEntire f (z/(√(k:ℝ):ℂ))‖^(2*(k:ℝ))) complexG := by
    by_contra hn
    exact hpos.ne' (integral_undef hn)
  have mm : Measurable (fun z => ‖capEntire f z‖^(2*(k:ℝ))) :=
    (capEntire_differentiable hf).continuous.measurable.norm.pow_const _
  exact (density_change_variables (by fun_prop) (complexG_density (Nat.cast_pos.mpr hk)) mm hi).1

theorem planeBase_pow_integer (k : ℕ) (hk : 0 < k) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) :
    Integrable (fun z => planeBase (capEntire f) z ^ k) volume := by
  have hi := (planeMass_of_integer k hk hf hm).const_mul (π/(k:ℝ))
  have e (z : ℂ) : π/(k:ℝ)*planeMass (capEntire f) k z = planeBase (capEntire f) z^k := by
    rw [planeMass_eq,Real.rpow_natCast]
    field_simp
  simp_rw [e] at hi
  exact hi

theorem planeMass_integrable (hq : 2 ≤ q) (hf : MemLp f 2 standardG)
    (hm : (∫ y, f y ∂standardG) = 0) : Integrable (planeMass (capEntire f) q) volume := by
  let k := ⌊q⌋₊
  have hq0 : 0 ≤ q := by linarith
  have hk : (k:ℝ) ≤ q := Nat.floor_le hq0
  have hk' : q < ((k+1:ℕ):ℝ) := by simpa using Nat.lt_floor_add_one q
  have hp : 0 < k := by
    apply Nat.floor_pos.mpr
    linarith
  have hi := (planeBase_pow_integer k hp hf hm).add (planeBase_pow_integer (k+1) (by omega) hf hm)
  have mc := (capEntire_differentiable hf).continuous
  have mb : Measurable (planeBase (capEntire f)) := by unfold planeBase; fun_prop
  have hi' : Integrable (fun z => (planeBase (capEntire f) z)^q) volume := by
    apply hi.mono' (mb.pow_const q).aestronglyMeasurable
    apply ae_of_all
    intro z
    have h0 := planeBase_nonneg (capEntire f) z
    rw [Real.norm_of_nonneg (Real.rpow_nonneg h0 _),Pi.add_apply]
    rcases le_total (planeBase (capEntire f) z) 1 with hl|hr
    · refine le_add_of_le_of_nonneg ?_ (pow_nonneg h0 _)
      rcases h0.eq_or_lt with e|hpos
      · rw [← e,Real.zero_rpow (by linarith : q ≠ 0)]
        exact pow_nonneg le_rfl _
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_ge hpos hl hk
    · refine le_add_of_nonneg_of_le (pow_nonneg h0 _) ?_
      simpa only [Real.rpow_natCast] using Real.rpow_le_rpow_of_exponent_le hr hk'.le
  have e : planeMass (capEntire f) q = fun z => q/π * planeBase (capEntire f) z ^ q :=
    funext (planeMass_eq _ _)
  rw [e]
  exact hi'.const_mul _

end
end V8.RealModel
