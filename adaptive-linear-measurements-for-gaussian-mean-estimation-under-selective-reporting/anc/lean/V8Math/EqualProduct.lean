import V8Math.CommonDensity
import V8Math.EqualMoments

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem GaussianChiSquare.product {P : Measure ℝ} [IsProbabilityMeasure P] {d : ℝ}
    (hd : GaussianChiSquare P d) (n : ℕ) :
    ∃ L : (Fin n → ℝ) → ℝ,
      ProjectedDensity id (copies P n) (copies standardG n) L ∧ MemLp L 2 (copies standardG n) ∧
      (∫ y, L y^2 ∂copies standardG n) = (1+d)^n := by
  obtain ⟨p,mp,hp,he,hi,hh⟩ := hd
  have hl : ProjectedDensity id P standardG p := ⟨mp,hp,by rw [Measure.map_id,he]⟩
  have hu : MemLp (fun y => p y-1) 2 standardG :=
    (memLp_two_iff_integrable_sq (mp.sub measurable_const).aestronglyMeasurable).mpr hi
  have hk : MemLp p 2 standardG := by
    have h : (fun y => p y - 1) + (fun _ => (1:ℝ)) = p := by ext y;simp
    rw [← h]
    exact hu.add (memLp_const _)
  have hs : (∫ y, p y^2 ∂standardG) = 1+d := by
    rw [unit_variance hk (hl.unit_mass measurable_id)] at hh
    linarith
  refine ⟨productWeight n p,hl.power measurable_id n,productWeight_lp n mp hk,?_⟩
  have heq (y : Fin n → ℝ) : productWeight n p y^2 = productWeight n (fun z => p z^2) y :=
    (Finset.prod_pow _ _ _).symm
  simp_rw [heq]
  rw [productWeight_mean,hs]

theorem GaussianChiSquare.nonneg {P : Measure ℝ} {d : ℝ} (hd : GaussianChiSquare P d) : 0 ≤ d := by
  obtain ⟨p,_,_,_,_,rfl⟩ := hd
  exact integral_nonneg fun _ => sq_nonneg _

theorem chi_common_power {P Q : Measure ℝ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    {d e a : ℝ} (hp : GaussianChiSquare P d) (hq : GaussianChiSquare Q e)
    (hl : √d ≤ a) (hr : √e ≤ a) (n : ℕ) :
    CommonMass (copies P n) (copies Q n) (1-√((1+a^2)^n-1)) := by
  obtain ⟨p,mp,ip,ep⟩ := hp.product n
  obtain ⟨q,mq,iq,eq⟩ := hq.product n
  have hh {z : ℝ} (hz : 0 ≤ z) (hb : √z ≤ a) : √((1+z)^n-1) ≤ √((1+a^2)^n-1) := by
    have h : z ≤ a^2 := by
      have hh := pow_le_pow_left₀ (Real.sqrt_nonneg _) hb 2
      rwa [Real.sq_sqrt hz] at hh
    gcongr
  exact common_density mp mq ip iq (by rw [ep];exact hh hp.nonneg hl)
    (by rw [eq];exact hh hq.nonneg hr)

theorem power_geometric {x : ℝ} (hx : x ∈ Icc (0:ℝ) 1) {n : ℕ} (hn : (n:ℝ)*x < 1) :
    (1+x)^n ≤ 1/(1-(n:ℝ)*x) := by
  rw [le_div_iff₀ (sub_pos.mpr hn)]
  have hi := one_add_mul_le_pow (show -2 ≤ -x by linarith [hx.2]) n
  have he : 1-(n:ℝ)*x ≤ (1-x)^n := by simpa [sub_eq_add_neg] using hi
  apply (mul_le_mul_of_nonneg_left he (by have := hx.1;positivity :
    0 ≤ (1+x)^n)).trans
  rw [← mul_pow]
  exact pow_le_one₀ (mul_nonneg (by linarith [hx.1]) (by linarith [hx.2])) (by nlinarith [sq_nonneg x])

namespace EqualGroups

def variationBound := √((1+(0.0038:ℝ)^2)^100-1)

set_option maxRecDepth 5000 in
theorem variation_lt : variationBound < 0.0381 := by
  rw [variationBound,Real.sqrt_lt' (by norm_num)]
  have h := power_geometric (x := 0.0038^2) (by constructor <;> norm_num)
    (n := 100) (by norm_num)
  have hs : 1/(1-((100:ℕ):ℝ)*0.0038^2) - 1 < 0.0381^2 := by norm_num
  exact (sub_le_sub h (le_refl (1:ℝ))).trans_lt hs

theorem risk_gt : 0.153 < u^2*(1-variationBound) := by
  have h := mul_le_mul (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 0.3989) u_bounds.1.le 2)
    (show 1-0.0381 ≤ 1-variationBound by linarith [variation_lt]) (by norm_num) (sq_nonneg u)
  exact lt_of_lt_of_le (by norm_num) h

end EqualGroups

end
end V8.RealModel
