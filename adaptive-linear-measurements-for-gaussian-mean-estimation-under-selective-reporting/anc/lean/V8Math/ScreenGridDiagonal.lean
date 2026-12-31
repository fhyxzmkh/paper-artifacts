import V8Math.ScreenGridMixed

open MeasureTheory Set
open scoped BigOperators
set_option autoImplicit false
set_option maxHeartbeats 950000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

private theorem measurable_cappedBelow {n : ℕ} (k : ℕ) (x : ℝ) :
    Measurable (fun y : Reports n => ((min k (Ranks.below y x):ℕ):ℝ)) :=
  (measurable_of_countable (fun j : ℕ => ((min k j:ℕ):ℝ))).comp
    (Ranks.below_meas measurable_id measurable_const)

private theorem cappedBelow_bounds {n : ℕ} (k : ℕ) (x : ℝ) (y : Reports n) :
    ((min k (Ranks.below y x):ℕ):ℝ) ∈ Icc 0 (k:ℝ) :=
  ⟨Nat.cast_nonneg _,by exact_mod_cast min_le_left k (Ranks.below y x)⟩

theorem cappedCellCount_product_integrable {n : ℕ} (k : ℕ) (a b c d : ℝ) :
    Integrable (fun y : Reports n => cappedCellCount k a b y * cappedCellCount k c d y)
      (uniformSample n) := by
  have hm (x z : ℝ) : Measurable (cappedCellCount (n:=n) k x z) :=
    (measurable_cappedBelow k z).sub (measurable_cappedBelow k x)
  have hb (x z : ℝ) (y : Reports n) : |cappedCellCount k x z y| ≤ (k:ℝ) := by
    apply abs_le.mpr
    change -(k:ℝ) ≤ _ - _ ∧ _ - _ ≤ (k:ℝ)
    have hx := cappedBelow_bounds k x y
    have hz := cappedBelow_bounds k z y
    exact ⟨by linarith only [hx.2,hz.1],by linarith only [hx.1,hz.2]⟩
  refine Integrable.of_bound (μ:=uniformSample n) ((hm a b).mul (hm c d)).aestronglyMeasurable
    ((k:ℝ)^2) (ae_of_all _ fun y => ?_)
  rw [Real.norm_eq_abs,abs_mul,pow_two]
  exact mul_le_mul (hb a b y) (hb c d y) (abs_nonneg _) (Nat.cast_nonneg _)

private theorem cappedBelow_sq_integrable {n : ℕ} (k : ℕ) (x : ℝ) :
    Integrable (fun y : Reports n => ((min k (Ranks.below y x):ℕ):ℝ)^2) (uniformSample n) := by
  refine Integrable.of_bound (μ:=uniformSample n) ((measurable_cappedBelow k x).pow_const 2).aestronglyMeasurable
    ((k:ℝ)^2) (ae_of_all _ fun y => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (cappedBelow_bounds k x y).1 (cappedBelow_bounds k x y).2 2

theorem square_cappedCellCount_integral {n k : ℕ} (hk : 0 < k) {a b : ℝ}
    (ha : a ∈ Icc 0 1) (hb : b ∈ Icc 0 1) (hab : a ≤ b) :
    (∫ y : Reports (n+1), (cappedCellCount k a b y)^2 ∂uniformSample (n+1)) =
      cappedMoment (n+1) k 2 b-cappedMoment (n+1) k 2 a -
        2*((n+1:ℝ)*a)*(cappedMoment n (k-1) 1 b-cappedMoment n (k-1) 1 a) := by
  have hzero : ∀ᵐ y : Reports (n+1) ∂uniformSample (n+1), Ranks.below y 0 = 0 := by
    filter_upwards [Ranks.sample_interior (n+1)] with y hy
    simp [Ranks.below,fun i => not_lt.mpr (hy i).1.le]
  have hid : ∀ᵐ y : Reports (n+1) ∂uniformSample (n+1),
      (cappedCellCount k a b y)^2 =
        ((min k (Ranks.below y b):ℕ):ℝ)^2 - ((min k (Ranks.below y a):ℕ):ℝ)^2 -
          2*(cappedCellCount k 0 a y*cappedCellCount k a b y) := by
    filter_upwards [hzero] with y hy
    simp only [cappedCellCount,hy,min_zero,Nat.cast_zero,sub_zero]
    ring
  rw [integral_congr_ae hid]
  have hA := cappedBelow_sq_integrable (n:=n+1) k a
  have hB := cappedBelow_sq_integrable (n:=n+1) k b
  have hP := cappedCellCount_product_integrable (n:=n+1) k 0 a a b
  have hBA : Integrable (fun y : Reports (n+1) =>
      ((min k (Ranks.below y b):ℕ):ℝ)^2-((min k (Ranks.below y a):ℕ):ℝ)^2)
        (uniformSample (n+1)) := hB.sub hA
  rw [integral_sub hBA (hP.const_mul 2),integral_sub hB hA,integral_const_mul,
    cappedMoment_integral _ _ _ hb,cappedMoment_integral _ _ _ ha,
    mixed_cappedCellCount_integral hk (by constructor <;> norm_num) ha ha hb ha.1 le_rfl hab,
    sub_zero]
  ring

end ScreenGrid
end
end V8.RealModel