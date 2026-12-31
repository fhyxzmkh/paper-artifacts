import V8Math.GainTaylor

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {h : ℝ → ℝ} {ε : ℝ}

abbrev gainLaw (ε : ℝ) (h : ℝ → ℝ) :=
  groupLaw (shapeLaw ε h) (shapeLaw ε h) (shapeLaw ε h)

theorem gain_density (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    ProjectedDensity id (gainLaw ε h) groupG (fullWeight (shapeWeight ε h)) := by
  let _ := hh.prob he
  have hd := shape_density hh he
  exact hd.prod (hd.prod hd measurable_id measurable_id) measurable_id
    (measurable_id.prodMap measurable_id)

theorem gain_density_le (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) (p : Group3) :
    fullWeight (shapeWeight ε h) p ≤ (1+ε)^3 := by
  have hb := interval_mul (sub_nonneg.mpr he.2) (hh.range he.1 p.2.1) (hh.range he.1 p.2.2)
  rw [show (1+ε)^3=(1+ε)*(1+ε)^2 by ring]
  exact mul_le_mul (hh.range he.1 p.1).2 hb.2 ((sq_nonneg _).trans hb.1) (by linarith [he.1])

theorem gain_density_uniform (hh : BandShape h) (he : ε ∈ Icc (0:ℝ) 1) :
    UniformBound (fullWeight (shapeWeight ε h)) := by
  refine ⟨(1+ε)^3,pow_nonneg (by linarith [he.1]) _,fun p => ?_⟩
  rw [abs_of_nonneg ((gain_density hh he).2.1 _)]
  exact gain_density_le hh he p

theorem groupTest_meas (hh : BandShape h) : Measurable (groupTest h) :=
  ((hh.meas.comp measurable_fst).add (hh.meas.comp measurable_snd.fst)).add
    (hh.meas.comp measurable_snd.snd)

theorem groupTest_bound (hh : BandShape h) (p : Group3) : |groupTest h p| ≤ 3 := by
  apply (abs_add_le _ _).trans
  linarith only [abs_add_le (h p.1) (h p.2.1),hh.bound p.1,hh.bound p.2.1,hh.bound p.2.2]

theorem gain_density_error (hh : BandShape h) (he : 0 ≤ ε) (p : Group3) :
    |fullWeight (shapeWeight ε h) p-1-ε*groupTest h p| ≤ (3+ε)*ε^2 := by
  have hb (x y : ℝ) : |h x*h y| ≤ 1 := by
    rw [abs_mul];exact (mul_le_mul (hh.bound x) (hh.bound y) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _)
  have ht : |ε*(h p.1*h p.2.1*h p.2.2)| ≤ ε := by
    rw [abs_mul,abs_of_nonneg he,abs_mul]
    exact mul_le_of_le_one_right he ((mul_le_mul (hb _ _) (hh.bound _) (abs_nonneg _) zero_le_one).trans_eq
      (one_mul _))
  have heq : fullWeight (shapeWeight ε h) p-1-ε*groupTest h p =
      ((h p.1*h p.2.1+h p.1*h p.2.2)+h p.2.1*h p.2.2+ε*(h p.1*h p.2.1*h p.2.2))*ε^2 := by
    simp only [fullWeight,tripleOuter,pairOuter,shapeWeight,groupTest]
    ring
  rw [heq,abs_mul,abs_of_nonneg (sq_nonneg ε)]
  apply mul_le_mul_of_nonneg_right _ (sq_nonneg _)
  refine (abs_add_le _ _).trans (add_le_add ?_ ht)
  apply (abs_add_le _ _).trans
  linarith only [abs_add_le (h p.1*h p.2.1) (h p.1*h p.2.2),hb p.1 p.2.1,hb p.1 p.2.2,
    hb p.2.1 p.2.2]

end
end V8.RealModel
