import Converse
import WordChannel
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
namespace Dropout
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

variable {ι : Type*}

/-- A tilt of an independent bounded test vector, with no clipping
    of the fixed candidate. The penalty is quadratic in the candidate. -/
theorem fixed_vector_test (I : Finset ι) (T : ι → Ω → ℝ) (g : ι → ℝ) (b : ℝ)
    (hi : iIndepFun T μ) (hm : ∀ i, AEMeasurable (T i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |T i x| ≤ b) :
    let W := fun x => ∑ i ∈ I,
      (g i*(T i x - ∫ t, T i t ∂μ) - (2*b*g i)^2/8)
    Integrable (fun x => Real.exp (W x)) μ ∧
      (∫ x, Real.exp (W x) ∂μ) ≤ 1 := by
  intro W
  let U := fun i x => g i*T i x
  let v := fun i => |g i| *b
  have hu : iIndepFun U μ := hi.comp (γ:=fun _ => ℝ)
    (fun i z => g i*z) (fun _ => measurable_const.mul measurable_id)
  have hu' : ∀ i, AEMeasurable (U i) μ := fun i => (hm i).const_mul _
  have hv : ∀ i, ∀ᵐ x ∂μ, U i x ∈ Set.Icc (-v i) (v i) := by
    intro i
    filter_upwards [hb i] with x hx
    apply abs_le.mp
    unfold U v
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have e : W = gain μ I U (fun i => -v i) v := by
    funext x
    unfold W gain
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    unfold v U
    rw [integral_const_mul]
    dsimp only
    rcases le_total 0 (g i) with h|h
    · simp only [abs_of_nonneg h]
      ring
    · simp only [abs_of_nonpos h]
      ring
  rw [e]
  exact exponential_gain I U (fun i => -v i) v hu hu' hv

theorem local_test_mgf (I : Finset ι) (T : ι → Ω → ℝ) (Y : ι → ℝ) (b l : ℝ)
    (hi : iIndepFun T μ) (hm : ∀ i, AEMeasurable (T i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |T i x| ≤ b) :
    let W := fun x => l*(∑ i ∈ I, (T i x - ∫ t, T i t ∂μ)*Y i) -
      (2*b*l)^2/8 * ∑ i ∈ I, (Y i)^2
    Integrable (fun x => Real.exp (W x)) μ ∧
      (∫ x, Real.exp (W x) ∂μ) ≤ 1 := by
  intro W
  have e : W = fun x => ∑ i ∈ I,
      (l*Y i*(T i x - ∫ t, T i t ∂μ) - (2*b*(l*Y i))^2/8) := by
    funext x
    unfold W
    rw [mul_sum,mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intros
    ring
  rw [e]
  exact fixed_vector_test I T (fun i => l*Y i) b hi hm hb

theorem gap_test_mgf (I : Finset ι) (X : ι → Ω → ℝ) (Y m : ι → ℝ) (B : ℝ)
    (hB : 0 < B) (hi : iIndepFun X μ) (hm : ∀ i, AEMeasurable (X i) μ)
    (hmean : ∀ i, (∫ x, X i x ∂μ) = m i)
    (hb : ∀ i, ∀ᵐ x ∂μ, |X i x - m i| ≤ B/2) :
    let W := fun x => 2/B^2 *
      (∑ i ∈ I, ((X i x - m i)^2 - (X i x - Y i)^2))
    Integrable (fun x => Real.exp (W x)) μ ∧
      (∫ x, Real.exp (W x) ∂μ) ≤ 1 := by
  intro W
  let g := fun i => 4*(Y i-m i)/B^2
  let v := fun i => |g i| *B/2
  let U := fun i x => g i*X i x
  let a := fun i => g i*m i-v i
  let b := fun i => g i*m i+v i
  have hu : iIndepFun U μ := hi.comp (γ:=fun _ => ℝ)
    (fun i z => g i*z) (fun _ => measurable_const.mul measurable_id)
  have hu' : ∀ i, AEMeasurable (U i) μ := fun i => (hm i).const_mul _
  have hv : ∀ i, ∀ᵐ x ∂μ, U i x ∈ Set.Icc (a i) (b i) := by
    intro i
    filter_upwards [hb i] with x hx
    have h : |g i*(X i x-m i)| ≤ v i := by
      rw [abs_mul]
      unfold v
      rw [mul_div_assoc]
      exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    obtain ⟨h1,h2⟩ := abs_le.mp h
    unfold U a b
    constructor <;> linarith
  have e : W = gain μ I U a b := by
    funext x
    unfold W gain
    rw [mul_sum,← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    have pen : (b i - a i)^2 = (g i * B)^2 := by
      unfold a b v
      rw [show g i*m i+|g i| *B/2-(g i*m i-|g i| *B/2) = |g i| *B by ring]
      rw [mul_pow,sq_abs,mul_pow]
    unfold U
    rw [pen,integral_const_mul,hmean]
    unfold g
    linarith [homogeneous_gain (X i x) (m i) (Y i) B hB]
  rw [e]
  exact exponential_gain I U a b hu hu' hv

/- A lower certificate even before assuming a finite expected length.
    A finite sub-sum of nonnegative word divergences exceeds any t < G. -/
omit [IsProbabilityMeasure μ] in
theorem partial_word_lower (p W : AuxWord → Ω → ℝ) (t G : ℝ) (ht : t < G)
    (hp : ∀ m, ∀ᵐ x ∂μ, 0 ≤ p m x)
    (hi : ∀ m, Integrable (p m) μ)
    (hk : ∀ m, Integrable (fun x => p m x *
        (Real.log (p m x) - Real.log (∫ y, p m y ∂μ))) μ)
    (hw : ∀ m, Integrable (fun x => p m x * W m x) μ)
    (he : ∀ m, Integrable (fun x => Real.exp (W m x)) μ)
    (hb : ∀ m, (∫ x, Real.exp (W m x) ∂μ) ≤ 1)
    (gainSum : HasSum (fun m => ∫ x, p m x * W m x ∂μ) G) :
    ∃ F : Finset AuxWord, t < ∑ m ∈ F, wordKL μ (p m) := by
  have h : Tendsto (fun s : Finset AuxWord => ∑ m ∈ s, ∫ x, p m x * W m x ∂μ)
      atTop (nhds G) := gainSum
  obtain ⟨F,hF⟩ := (h.eventually (lt_mem_nhds ht)).exists
  exact ⟨F, lt_of_lt_of_le hF (sum_le_sum fun m _ =>
    word_variational (p m) (W m) (hp m) (hi m) (hk m) (hw m) (he m) (hb m))⟩

end Dropout

#print axioms Dropout.fixed_vector_test
#print axioms Dropout.local_test_mgf
#print axioms Dropout.gap_test_mgf
#print axioms Dropout.partial_word_lower
