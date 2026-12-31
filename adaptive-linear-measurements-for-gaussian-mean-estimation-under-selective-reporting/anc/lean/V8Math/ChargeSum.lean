import V8Math.ChargeHistory

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I : Type} [Fintype I] {n : ℕ} {r s R : ℝ} {l j : ℕ} {f : ℝ → ℝ}

namespace BatchPath

def charged (d : BatchPath I n) (i : I) (r s R : ℝ) (l j : ℕ) (f : ℝ → ℝ)
    (z : (I → ℝ) × (I → ℝ)) :=
  markWeight f (latentCoord i r s z) * d.meter i r R l j z.1

theorem charged_int (d : BatchPath I n) (i : I) (hrs : r^2+s^2=1)
    (hR : 2 ≤ R) (l j : ℕ) (hf : MemLp f 2 standardG) :
    Integrable (d.charged i r s R l j f) (PairReference I) := by
  refine (latent_mark_int i hrs hf).mul_bdd
    ((d.meter_meas i r R l j).comp measurable_fst).aestronglyMeasurable
    (c := 1) (ae_of_all _ fun z => ?_)
  have h := d.meter_range i r hR l j z.1
  exact (Real.norm_of_nonneg h.1).trans_le h.2

theorem charged_diff (d : BatchPath I n) (i : I) (r s R : ℝ) (l j : ℕ) (f : ℝ → ℝ)
    (z : (I → ℝ) × (I → ℝ)) :
    d.charged i r s R l (j+1) f z - d.charged i r s R l j f z =
    batchDiff (d.rows j) (d.fresh j) i r R (roundLevel l R (j+1)) (d.charge i r R l j) f
      ((d.hist j z.1,latentCoord i r s z),gainValue (d.fresh j) (d.hist j) i r z) := by
  rw [charged,charged,← mul_sub,d.meter_eq,d.mean_step,d.spent_step]
  rfl

theorem charged_increase (d : BatchPath I n) (i : I) (hrs : r^2+s^2=1) (hr : r^2 < 1)
    (hR : 2 ≤ R) (hj : j < l) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hF : InRange R f) :
    (∫ z, d.charged i r s R l (j+1) f z ∂PairReference I) -
      (∫ z, d.charged i r s R l j f z ∂PairReference I) ≤
    307230*roundWeight l R*priorEnergy f*(∫ x, d.extra i r j x ∂gaussianRows I) := by
  rw [← integral_sub (d.charged_int i hrs hR l (j+1) hf) (d.charged_int i hrs hR l j hf)]
  simp_rw [d.charged_diff]
  have h := (d.before j).charge_step i hrs hr (roundLevel_mono hR l (Nat.le_succ j))
    (roundLevel_one hR l j) (d.charge_meas i r R l j) (d.ready i r hR hj.le) mf hf hF
  refine h.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right ?_
    (priorEnergy_nonneg f)) (integral_nonneg fun _ => amount_nonneg _ _ _ _))
  refine (mul_le_mul_of_nonneg_left (roundLevel_ratio hR hj) (by positivity)).trans_eq ?_
  rw [roundWeight]
  ring

theorem charge_sum (d : BatchPath I n) (i : I) (hrs : r^2+s^2=1) (hr : r^2 < 1)
    (hR : 2 ≤ R) (hj : j ≤ l) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hF : InRange R f) :
    (∫ z, d.charged i r s R l j f z ∂PairReference I) ≤
    307230*roundWeight l R*priorEnergy f*(∫ x, d.spent i r j x ∂gaussianRows I) := by
  induction j with
  | zero =>
    have h₀ (z) : d.charged i r s R l 0 f z = 0 := by simp [charged,meter,charge]
    simp only [h₀,fun x => (d.initial i r x).2,integral_zero,mul_zero,le_refl]
  | succ j ih =>
    have h := d.charged_increase i hrs hr hR (show j < l from hj) mf hf hF
    simp_rw [d.spent_step i r j]
    rw [integral_add (d.spent_int i hr j) (d.extra_int i hr j)]
    linarith only [h,ih (Nat.le_of_succ_le hj)]

theorem charge_budget (d : BatchPath I n) (hrs : r^2+s^2=1) (hr : r^2 < 1)
    (hR : 2 ≤ R) (l : ℕ) (mf : Measurable f) (hf : MemLp f 2 standardG)
    (hF : InRange R f) :
    (∫ z, ∑ i, d.charged i r s R l l f z ∂PairReference I) ≤
    307230*roundWeight l R*priorEnergy f*n := by
  rw [integral_finsetSum _ (fun i _ => d.charged_int i hrs hR l l hf)]
  refine (Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => d.charge_sum i hrs hr hR (le_refl l) mf hf hF)).trans ?_
  rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => d.spent_int i hr l)]
  have hj := priorEnergy_nonneg f
  have hw := zero_lt_one.trans_le (roundWeight_one l (show 1 ≤ R by linarith))
  exact mul_le_mul_of_nonneg_left ((d.before l).mean_budget hrs).2 (by positivity)

end BatchPath

end
end V8.RealModel
