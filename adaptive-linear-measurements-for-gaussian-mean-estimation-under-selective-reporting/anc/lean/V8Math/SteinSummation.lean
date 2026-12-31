import V8Math.SteinGradient

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {I J : Type} [Fintype I] [Fintype J] {B : J → I → ℝ} {d : ℝ}
    {r : RampDuo I} {b : (J → ℝ) → ℝ} {G : J → (J → ℝ) → ℝ}

def RampDuo.kernelRow (r : RampDuo I) (d : ℝ) (c w : I → ℝ) (x : Bool × (I → ℝ)) :=
  ∑ i, (c i*w i)*r.kernel d i x

theorem RampDuo.kernelRow_meas (r : RampDuo I) (d : ℝ) (c w : I → ℝ) :
    Measurable (r.kernelRow d c w) :=
  Finset.measurable_fun_sum _ fun i _ => (r.kernel_meas d i).const_mul _

theorem RampDuo.kernelRow_bound (r : RampDuo I) (hd : 0 < d) (c w : I → ℝ) :
    UniformBound (r.kernelRow d c w) :=
  UniformBound.sum (u := fun i x => (c i*w i)*r.kernel d i x)
    (fun i => (UniformBound.const _).mul (r.kernel_bound hd i))

theorem PosteriorGradient.coordinate (hG : PosteriorGradient r d B b G) (ho : OrthoRows B)
    (hd : 0 < d) (h : ConditionalView (steinRead B) (r.law d) fairSign b)
    (hb : UniformBound b) (i : I) :
    (∫ x, b (steinRead B x)*x.2 i ∂r.law d) =
      ∑ j, B j i * ∫ x, G j (steinRead B x)*r.kernel d i x ∂r.law d := by
  have mt := steinRead_meas B
  obtain ⟨g,hg,bg⟩ := conditionalView_bounded mt (r.kernel_meas d i) (r.kernel_bound hd i) (r.law d)
  rw [coordinate_gradient ho hd h hb i hg bg]
  let T := steinRead B
  let A := fun x => (fairSign x-b (T x))*g (T x)
  have mA : Measurable A := (fairSign_meas.sub (h.1.comp mt)).mul (hg.1.comp mt)
  have bA : UniformBound A := (fairSign_bound.sub (hb.comp T)).mul (bg.comp T)
  have hi (j) : Integrable (fun x => A x*(readColumn B i j*r.rate d (B j) x)) (r.law d) :=
    (bA.mul ((UniformBound.const _).mul (r.rate_bound hd _))).integrable
      (mA.mul ((r.rate_meas _ _).const_mul _))
  simp_rw [RampDuo.rate_mix,Finset.mul_sum]
  rw [integral_finsetSum _ (fun j _ => hi j)]
  apply Finset.sum_congr rfl
  intro j _
  rw [← hG.test_kernel hd h hb i hg bg j,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by simp only [readColumn];ring)

theorem PosteriorGradient.row (hG : PosteriorGradient r d B b G) (ho : OrthoRows B)
    (hd : 0 < d) (h : ConditionalView (steinRead B) (r.law d) fairSign b)
    (hb : UniformBound b) (c : I → ℝ) :
    (∫ x, b (steinRead B x)*rowRead c x.2 ∂r.law d) =
      ∑ j, ∫ x, G j (steinRead B x)*r.kernelRow d c (B j) x ∂r.law d := by
  have mt := steinRead_meas B
  have hi (i) : Integrable (fun x => b (steinRead B x)*(c i*x.2 i)) (r.law d) :=
    ((hb.comp (steinRead B)).two (h.1.comp mt)).integrable_mul ((r.read_lp _ i).const_mul _)
  simp_rw [rowRead,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  have he (i : I) : (∫ x, b (steinRead B x)*(c i*x.2 i) ∂r.law d) =
      ∑ j, c i*(B j i * ∫ x, G j (steinRead B x)*r.kernel d i x ∂r.law d) := by
    rw [← Finset.mul_sum,← hG.coordinate ho hd h hb i,← integral_const_mul]
    exact integral_congr_ae (ae_of_all _ fun x => mul_left_comm _ _ _)
  simp_rw [he]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  have hj (i) : Integrable (fun x => G j (steinRead B x)*(c i*B j i*r.kernel d i x)) (r.law d) :=
    (((hG j).2.comp (steinRead B)).mul
      ((UniformBound.const _).mul (r.kernel_bound hd i))).integrable
      (((hG j).1.1.comp mt).mul ((r.kernel_meas _ _).const_mul _))
  simp_rw [RampDuo.kernelRow,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hj i)]
  apply Finset.sum_congr rfl
  intro i _
  rw [← integral_const_mul,← integral_const_mul]
  exact integral_congr_ae (ae_of_all _ fun x => by dsimp only;ring)

end
end V8.RealModel
