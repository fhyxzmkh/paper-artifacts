import V8Math.PairMeans

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

/-- A measurable real function of a standard Gaussian with all natural moments. -/
structure GaussianMoments (f : ℝ → ℝ) : Prop where
  meas : Measurable f
  int_pow : ∀ k : ℕ, Integrable (fun x => f x^k) standardG

variable {f g : ℝ → ℝ}

theorem GaussianMoments.int (hf : GaussianMoments f) : Integrable f standardG := by
  simpa using hf.int_pow 1

theorem GaussianMoments.lp (hf : GaussianMoments f) : MemLp f 2 standardG :=
  (memLp_two_iff_integrable_sq hf.meas.aestronglyMeasurable).mpr (hf.int_pow 2)

theorem GaussianMoments.pow (hf : GaussianMoments f) (j : ℕ) :
    GaussianMoments (fun x => f x^j) := by
  refine ⟨hf.meas.pow_const j, fun k => ?_⟩
  simp_rw [← pow_mul]
  exact hf.int_pow _

theorem GaussianMoments.mul (hf : GaussianMoments f) (hg : GaussianMoments g) :
    GaussianMoments (fun x => f x*g x) := by
  refine ⟨hf.meas.mul hg.meas,fun k => ?_⟩
  simp_rw [mul_pow]
  exact (hf.pow k).lp.integrable_mul (hg.pow k).lp

theorem GaussianMoments.add (hf : GaussianMoments f) (hg : GaussianMoments g) :
    GaussianMoments (fun x => f x+g x) := by
  refine ⟨hf.meas.add hg.meas,fun k => ?_⟩
  simp_rw [add_pow]
  apply integrable_finsetSum
  intro i _
  exact ((hf.pow i).mul (hg.pow (k-i))).int.mul_const _

theorem GaussianMoments.neg (hf : GaussianMoments f) :
    GaussianMoments (fun x => -f x) := by
  refine ⟨hf.meas.neg,fun k => ?_⟩
  have he (x : ℝ) : (-f x)^k = (-1)^k*f x^k := by rw [← mul_pow,neg_one_mul]
  simp_rw [he]
  exact (hf.int_pow k).const_mul _

theorem GaussianMoments.sub (hf : GaussianMoments f) (hg : GaussianMoments g) :
    GaussianMoments (fun x => f x-g x) := by
  simp_rw [sub_eq_add_neg]
  exact hf.add hg.neg

theorem GaussianMoments.const (a : ℝ) : GaussianMoments (fun _ => a) :=
  ⟨measurable_const,fun _ => integrable_const _⟩

theorem GaussianMoments.id : GaussianMoments (fun x => x) :=
  ⟨measurable_id',standardG_power_int⟩

theorem GaussianMoments.scale (hf : GaussianMoments f) (a : ℝ) :
    GaussianMoments (fun x => a*f x) := (GaussianMoments.const a).mul hf

theorem GaussianMoments.abs (hf : GaussianMoments f) : GaussianMoments (fun x => |f x|) := by
  refine ⟨continuous_abs.measurable.comp hf.meas,fun k => ?_⟩
  simp_rw [← abs_pow]
  exact (hf.int_pow k).abs

theorem GaussianMoments.bounded (hf : UniformBound f) (hm : Measurable f) :
    GaussianMoments f := by
  obtain ⟨M,hM,h⟩ := hf
  refine ⟨hm,fun k => Integrable.of_bound (hm.pow_const k).aestronglyMeasurable (M^k) ?_⟩
  exact ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) (h x) _

theorem moments_pairP : GaussianMoments pairP :=
  (GaussianMoments.bounded ⟨1,zero_le_one,oddGaussianTail_bound⟩ oddGaussianTail_meas).scale 2

theorem moments_pairQ : GaussianMoments pairQ :=
  GaussianMoments.bounded ⟨1,zero_le_one,pairQ_bound⟩ pairQ_meas

theorem moments_signStep : GaussianMoments signStep :=
  GaussianMoments.bounded sign_shape.uniform signStep_meas

theorem moments_pairSlope : GaussianMoments pairSlope := by
  have hs : UniformBound tailSlope := ⟨_,biasUnit_pos.le,fun x => by
    rw [abs_of_nonneg (tailSlope_nonneg _)];exact tailSlope_bound _⟩
  exact (GaussianMoments.bounded hs tailSlope_meas).scale 2

theorem moments_quad : GaussianMoments quadHermite :=
  (GaussianMoments.id.pow 2).sub (GaussianMoments.const 1)

end
end V8.RealModel
