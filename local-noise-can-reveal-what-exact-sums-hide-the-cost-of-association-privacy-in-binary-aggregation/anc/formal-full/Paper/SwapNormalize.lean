import Paper.RowMoments
import Paper.SwapCumulant
import Mathlib.Analysis.Convex.Jensen
import Mathlib.Analysis.Convex.SpecificFunctions.Pow

set_option autoImplicit false

namespace Paper

open scoped BigOperators
open Set

variable {T : ℕ}

noncomputable def projectionScale (Q : Channel T) (v : Fin T → ℝ) (K : ℕ) : ℝ :=
  (∑ y, uniformAverage Q y * |rowProjection v y|^K)^((K : ℝ)⁻¹)

noncomputable def normalizedDirection (Q : Channel T) (v : Fin T → ℝ) (K : ℕ) (t : Fin T) : ℝ :=
  v t / projectionScale Q v K

theorem projectionScale_nonneg (Q : Channel T) (v : Fin T → ℝ) (K : ℕ) :
    0 ≤ projectionScale Q v K := by
  unfold projectionScale
  apply Real.rpow_nonneg
  exact Finset.sum_nonneg (fun y _ => mul_nonneg (uniformAverage_nonneg Q y) (by positivity))

theorem projectionScale_pow (Q : Channel T) (v : Fin T → ℝ) {K : ℕ} (hK : 0 < K) :
    projectionScale Q v K^K = ∑ y, uniformAverage Q y * |rowProjection v y|^K := by
  have hM : 0 ≤ ∑ y, uniformAverage Q y * |rowProjection v y|^K :=
    Finset.sum_nonneg (fun y _ => mul_nonneg (uniformAverage_nonneg Q y) (by positivity))
  have hK₀ : (K : ℝ) ≠ 0 := by exact_mod_cast hK.ne'
  unfold projectionScale
  rw [← Real.rpow_natCast, ← Real.rpow_mul hM, inv_mul_cancel₀ hK₀, Real.rpow_one]

theorem rowProjection_normalizedDirection (Q : Channel T) (v : Fin T → ℝ) (K : ℕ) (y : Row T) :
    rowProjection (normalizedDirection Q v K) y = rowProjection v y / projectionScale Q v K := by
  simp only [rowProjection, normalizedDirection, Finset.sum_div, div_mul_eq_mul_div]

theorem zero_projectionScale_on_support (Q : Channel T) (v : Fin T → ℝ) {K : ℕ} (hK : 0 < K)
    {ε : ℝ} (hQ : PureLDP Q ε) (hz : projectionScale Q v K = 0)
    {x y : Row T} (hxy : 0 < Q.weight x y) : rowProjection v y = 0 := by
  apply zero_average_projection_on_support Q ε hQ _ K _ x y hxy
  rw [← projectionScale_pow Q v hK, hz, zero_pow hK.ne']

theorem projectionMoment_normalizedDirection_average_top (Q : Channel T) (v : Fin T → ℝ)
    {K : ℕ} (hK : 0 < K) (hs : 0 < projectionScale Q v K) :
    ∑ y, uniformAverage Q y * |rowProjection (normalizedDirection Q v K) y|^K = 1 := by
  simp only [rowProjection_normalizedDirection, abs_div, abs_of_pos hs, div_pow, ← mul_div_assoc,
    ← Finset.sum_div, projectionScale_pow Q v hK]
  exact div_self (by rw [← projectionScale_pow Q v hK]; exact pow_ne_zero _ hs.ne')

private theorem normalized_absMoment_le_one {α : Type*} [Fintype α] (p z : α → ℝ)
    (hp : ∀ a, 0 ≤ p a) (hm : ∑ a, p a = 1) {K j : ℕ}
    (hK : 0 < K) (hj : j ≤ K) (hn : ∑ a, p a * |z a|^K = 1) :
    ∑ a, p a * |z a|^j ≤ 1 := by
  let r := (j : ℝ)/(K : ℝ)
  have hK₀ : 0 < (K : ℝ) := by exact_mod_cast hK
  have hr : 0 ≤ r ∧ r ≤ 1 := ⟨by unfold r; positivity,
    (div_le_one hK₀).2 (by exact_mod_cast hj)⟩
  have hh := (Real.concaveOn_rpow hr.1 hr.2).le_map_sum
    (t := Finset.univ) (w := p) (p := fun a => |z a|^K)
    (fun a _ => hp a) hm
    (fun a _ => show |z a|^K ∈ Set.Ici (0 : ℝ) from Set.mem_Ici.mpr (pow_nonneg (abs_nonneg (z a)) K))
  simp only [smul_eq_mul, hn, Real.one_rpow] at hh
  convert hh using 1
  apply Finset.sum_congr rfl
  intro a _
  congr 1
  rw [← Real.rpow_natCast, ← Real.rpow_natCast, ← Real.rpow_mul (abs_nonneg _)]
  congr 1
  unfold r
  field_simp

theorem normalizedDirection_absMoment_le (Q : Channel T) (v : Fin T → ℝ)
    {ε : ℝ} (hQ : PureLDP Q ε) {K j : ℕ}
    (hK : 0 < K) (hj : j ≤ K) (hs : 0 < projectionScale Q v K) (x : Row T) :
    ∑ y, Q.weight x y * |rowProjection (normalizedDirection Q v K) y|^j ≤ Real.exp ε := by
  let z := rowProjection (normalizedDirection Q v K)
  have hh := normalized_absMoment_le_one (uniformAverage Q) z (uniformAverage_nonneg Q)
    (uniformAverage_sum Q) hK hj (projectionMoment_normalizedDirection_average_top Q v hK hs)
  change ∑ y, Q.weight x y * |z y|^j ≤ _
  exact (rowMoment_le_exp_mul_average Q ε hQ x (fun y => |z y|^j) (fun _ => by positivity)).trans
    (by simpa only [mul_one] using mul_le_mul_of_nonneg_left hh (Real.exp_nonneg _))

theorem zero_projectionScale_realCumulant (Q : Channel T) (v : Fin T → ℝ)
    {ε : ℝ} (hQ : PureLDP Q ε) {K : ℕ} (hK : 0 < K) (hz : projectionScale Q v K = 0)
    (x : Row T) (j : ℕ) :
    projectionCumulant (Q.weight x) (rowProjection v) j = 0 := by
  have he : projectionCharacteristic (Q.weight x) (rowProjection v) = fun _ => 1 := by
    funext s
    unfold projectionCharacteristic complexExpectation
    have h (y : Row T) :
        (Q.weight x y : ℂ) * phase (s*rowProjection v y) = (Q.weight x y : ℂ) := by
      by_cases hy : 0 < Q.weight x y
      · rw [zero_projectionScale_on_support Q v hK hQ hz hy, mul_zero]
        simp [phase]
      · have hzero : Q.weight x y = 0 := le_antisymm (le_of_not_gt hy) (Q.nonneg x y)
        simp [hzero]
    simp only [h, ← Complex.ofReal_sum, Q.mass, Complex.ofReal_one]
  have hh := projectionCumulant_eq_log_derivative (Q.weight x) (rowProjection v) (Q.mass x) j
  rw [he] at hh
  simp only [Complex.log_one] at hh
  have hzero : iteratedDeriv j (fun _ : ℝ => (0 : ℂ)) 0 = 0 := by cases j <;> simp
  rw [hzero] at hh
  have hnz : Complex.I^j ≠ 0 := pow_ne_zero _ Complex.I_ne_zero
  exact_mod_cast ((mul_eq_zero.mp hh.symm).resolve_left hnz)

end Paper

