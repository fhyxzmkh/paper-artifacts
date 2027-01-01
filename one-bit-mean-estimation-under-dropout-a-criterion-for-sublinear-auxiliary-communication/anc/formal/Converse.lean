import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Finset
open scoped NNReal
noncomputable section
namespace Dropout
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Within one conditional experiment. U contains the fixed candidate's
    coefficients, so the lower/upper endpoints may vary with the coordinate. -/
def gain (μ : Measure Ω) (I : Finset ι) (U : ι → Ω → ℝ) (a b : ι → ℝ) (x : Ω) :=
  (∑ i ∈ I, (U i x - ∫ t, U i t ∂μ)) - ∑ i ∈ I, (b i - a i)^2 / 8

theorem exponential_gain (I : Finset ι) (U : ι → Ω → ℝ) (a b : ι → ℝ)
    (hi : iIndepFun U μ) (hm : ∀ i, AEMeasurable (U i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, U i x ∈ Set.Icc (a i) (b i)) :
    Integrable (fun x => Real.exp (gain μ I U a b x)) μ ∧
    (∫ x, Real.exp (gain μ I U a b x) ∂μ) ≤ 1 := by
  let X (i : ι) := fun x => U i x - ∫ t, U i t ∂μ
  let c (i : ι) : ℝ≥0 := (‖b i - a i‖₊ / 2)^2
  have hx : iIndepFun X μ := hi.comp (γ:=fun _ => ℝ)
    (fun i z => z - ∫ t, U i t ∂μ) (fun i => measurable_id.sub measurable_const)
  have h := HasSubgaussianMGF.sum_of_iIndepFun hx (s:=I) (c:=c)
    (fun i _ => hasSubgaussianMGF_of_mem_Icc (hm i) (hb i))
  have hpen : (∑ i ∈ I, (b i - a i)^2 / 8) = ((∑ i ∈ I, c i : ℝ≥0) : ℝ) / 2 := by
    rw [NNReal.coe_sum, Finset.sum_div]
    apply sum_congr rfl
    intro i _
    simp only [c, NNReal.coe_pow, NNReal.coe_div, NNReal.coe_two, coe_nnNorm, Real.norm_eq_abs]
    rw [div_pow, sq_abs]
    ring
  have h1 := h.integrable_exp_mul 1
  have h2 := h.mgf_le 1
  unfold mgf at h2
  simp only [one_mul, one_pow, mul_one] at h1 h2
  unfold gain
  simp_rw [Real.exp_sub, hpen]
  refine ⟨h1.div_const _, ?_⟩
  rw [integral_div]
  exact (div_le_one (Real.exp_pos _)).mpr h2

theorem gain_cap (I : Finset ι) (u m a b : ι → ℝ)
    (hu : ∀ i ∈ I, u i ≤ b i) (hm : ∀ i ∈ I, a i ≤ m i) :
    (∑ i ∈ I, (u i - m i)) - (∑ i ∈ I, (b i-a i)^2 / 8) ≤ 2*(I.card:ℝ) := by
  rw [← sum_sub_distrib]
  calc
    _ ≤ ∑ _i ∈ I, (2:ℝ) := by
      apply sum_le_sum
      intro i hi
      nlinarith [sq_nonneg (b i-a i-4),hu i hi,hm i hi]
    _ = _ := by rw [sum_const, nsmul_eq_mul, mul_comm]

theorem homogeneous_gain (x center y B : ℝ) (h : 0 < B) :
    (4*(y-center)/B^2)*(x-center) - (4*(y-center)/B^2*B)^2/8 =
    2/B^2*((x-center)^2-(x-y)^2) := by
  field_simp
  ring

theorem local_gain {d b v r t q : ℝ} (hb : 0 < b) (hv : 0 < v) (hr : 0 < r)
    (hs : v*d ≤ t) (he : q ≤ r*d) :
    let l := v/(b^2*r)
    v^2/(2*b^2*r)*d ≤ l*t - (2*b*l)^2/8*q := by
  intro l
  have hl : 0 < l := by unfold l; positivity
  refine le_trans (le_of_eq ?_) (sub_le_sub (mul_le_mul_of_nonneg_left hs hl.le)
    (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ (2*b*l)^2/8)))
  unfold l
  field_simp
  ring


def unitScore (z g : ℝ) := g*z - g^2/2
def capCoeff (g : ℝ) := max (-2) (min 2 g)

theorem bounded_score (z g : ℝ) (hz : |z| ≤ 2) :
    unitScore z g ≤ unitScore z (capCoeff g) ∧
    |unitScore z (capCoeff g)| ≤ 6 ∧ unitScore z (capCoeff g) ≤ 2 := by
  obtain ⟨hn,hp⟩ := abs_le.mp hz
  have hc : |capCoeff g| ≤ 2 := by
    unfold capCoeff
    exact abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he := abs_le.mp hc
  have h1 : |capCoeff g*z| ≤ 4 := by
    rw [abs_mul]
    exact (mul_le_mul hc hz (abs_nonneg _) (by norm_num)).trans (by norm_num)
  obtain ⟨hl,hu⟩ := abs_le.mp h1
  unfold unitScore
  constructor
  · unfold capCoeff
    rcases le_total g (-2) with h|h
    · rw [max_eq_left ((min_le_right _ _).trans h)]
      nlinarith [mul_nonneg (show 0 ≤ -2-g by linarith) (show 0 ≤ z+2 by linarith)]
    · rcases le_total g 2 with k|k
      · rw [min_eq_right k,max_eq_right h]
      rw [min_eq_left k, max_eq_right (by norm_num : (-2:ℝ) ≤ 2)]
      nlinarith [mul_nonneg (show 0 ≤ g-2 by linarith) (show 0 ≤ 2-z by linarith)]
  · have hh : z^2 ≤ 4 := by nlinarith
    have h2 : (capCoeff g)^2 ≤ 4 := by nlinarith [he.1,he.2]
    have hb : capCoeff g*z - (capCoeff g)^2/2 ≤ 2 := by
      nlinarith [sq_nonneg (capCoeff g - z)]
    exact ⟨abs_le.mpr ⟨by linarith,by linarith⟩,hb⟩

theorem score_lipschitz (z g h : ℝ) (hz : |z| ≤ 2) :
    |unitScore z (capCoeff g) - unitScore z (capCoeff h)| ≤ 4*|g-h| := by
  have aux (u v : ℝ) : capCoeff u - capCoeff v ≤ |u-v| := by
    unfold capCoeff
    have ha := abs_nonneg (u-v)
    have hb := le_abs_self (u-v)
    simp only [max_def,min_def]
    split_ifs <;> linarith
  have h0 : |capCoeff g - capCoeff h| ≤ |g-h| := by
    have h1 := aux h g
    rw [abs_sub_comm h g] at h1
    exact abs_le.mpr ⟨by linarith,aux g h⟩
  have hc (x : ℝ) : -2 ≤ capCoeff x ∧ capCoeff x ≤ 2 :=
    ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩
  have he : |z - (capCoeff g + capCoeff h)/2| ≤ 4 := by
    obtain ⟨hn,hp⟩ := abs_le.mp hz
    exact abs_le.mpr ⟨by linarith [(hc g).2,(hc h).2],by linarith [(hc g).1,(hc h).1]⟩
  rw [show unitScore z (capCoeff g) - unitScore z (capCoeff h) =
      (z - (capCoeff g + capCoeff h)/2)*(capCoeff g-capCoeff h) by unfold unitScore; ring,abs_mul]
  exact mul_le_mul he h0 (abs_nonneg _) (by norm_num)

theorem centered_score_mgf (I : Finset ι) (T : ι → Ω → ℝ) (g : ι → ℝ)
    (hi : iIndepFun T μ) (hm : ∀ i, AEMeasurable (T i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |T i x| ≤ 1) :
    (∫ x, Real.exp (∑ i ∈ I, unitScore (T i x - ∫ z, T i z ∂μ) (g i)) ∂μ) ≤ 1 := by
  let U (i : ι) (x : Ω) := g i * T i x
  have hu : iIndepFun U μ := hi.comp (γ:=fun _ => ℝ)
    (fun i z => g i*z) (fun i => measurable_const.mul measurable_id)
  have hm' : ∀ i, AEMeasurable (U i) μ := fun i => (hm i).const_mul _
  have hv (i : ι) : ∀ᵐ x ∂μ, U i x ∈ Set.Icc (-|g i|) |g i| := by
    filter_upwards [hb i] with x hx
    apply abs_le.mp
    unfold U
    rw [abs_mul]
    exact (mul_le_mul_of_nonneg_left hx (abs_nonneg _)).trans (by simp)
  have he := (exponential_gain I U _ _ hu hm' hv).2
  have heq (x : Ω) : gain μ I U (fun i => -|g i|) (fun i => |g i|) x =
      ∑ i ∈ I, unitScore (T i x - ∫ z, T i z ∂μ) (g i) := by
    unfold gain U unitScore
    rw [← sum_sub_distrib]
    apply sum_congr rfl
    intro i _
    rw [integral_const_mul,sub_neg_eq_add, ← two_mul, mul_pow,sq_abs]
    ring
  simp_rw [heq] at he
  exact he


def totalScore (I : Finset ι) (z g : ι → ℝ) :=
  ∑ j ∈ I, unitScore (z j) (capCoeff (g j))

theorem total_bounds (I : Finset ι) (z g : ι → ℝ) (hz : ∀ i ∈ I, |z i| ≤ 2) :
    (∑ i ∈ I, unitScore (z i) (g i)) ≤ totalScore I z g ∧
    -(6*(I.card:ℝ)) ≤ totalScore I z g ∧ totalScore I z g ≤ 2*(I.card:ℝ) := by
  have h := fun i hi => bounded_score (z i) (g i) (hz i hi)
  refine ⟨sum_le_sum (fun i hi => (h i hi).1),?_,?_⟩
  · have hc : -(6*(I.card:ℝ)) = ∑ _i ∈ I, (-6:ℝ) := by
      rw [sum_const,nsmul_eq_mul]
      ring
    rw [hc]
    exact sum_le_sum fun i hi => (abs_le.mp (h i hi).2.1).1
  · have hc : 2*(I.card:ℝ) = ∑ _i ∈ I, (2:ℝ) := by
      rw [sum_const,nsmul_eq_mul,mul_comm]
    rw [hc]
    exact sum_le_sum fun i hi => (h i hi).2.2

theorem total_shift (I : Finset ι) (z g h x y : ι → ℝ) (L : ℝ)
    (hz : ∀ i ∈ I, |z i| ≤ 2)
    (hg : ∀ i ∈ I, |g i - h i| ≤ L*|x i-y i|) :
    totalScore I z g ≤ totalScore I z h + 4*L*(∑ i ∈ I, |x i-y i|) := by
  rw [← sub_le_iff_le_add']
  unfold totalScore
  rw [← sum_sub_distrib, mul_sum]
  apply sum_le_sum
  intro i hi
  refine (le_abs_self _).trans ((score_lipschitz _ _ _ (hz i hi)).trans ?_)
  linarith [hg i hi]

/-- No normalization is assumed here. This is one fixed prediction in a
    conditional product experiment. -/
theorem candidate_mgf (I : Finset ι) (T : ι → Ω → ℝ) (g : ι → ℝ)
    (hi : iIndepFun T μ) (hm : ∀ i, AEMeasurable (T i) μ)
    (hb : ∀ i, ∀ᵐ x ∂μ, |T i x| ≤ 1) :
    (∫ x, Real.exp (totalScore I (fun i => T i x - ∫ z, T i z ∂μ) g) ∂μ) ≤ 1 :=
  centered_score_mgf I T (fun i => capCoeff (g i)) hi hm hb

end Dropout

namespace Dropout
variable {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Relative entropy in nats, expressed in terms of a density f with respect
    to the decoupled reference law. The convention at zero is automatic. -/
theorem variational (f W : Ω → ℝ) (hp : ∀ᵐ x ∂μ, 0 ≤ f x)
    (hf : Integrable f μ) (h1 : ∫ x, f x ∂μ = 1)
    (hw : Integrable (fun x => f x*W x) μ)
    (he : Integrable (fun x => Real.exp (W x)) μ)
    (hi : Integrable (fun x => f x*Real.log (f x)) μ)
    (hex : ∫ x, Real.exp (W x) ∂μ ≤ 1) :
    (∫ x, f x*W x ∂μ) ≤ ∫ x, f x*Real.log (f x) ∂μ := by
  have hh : (fun x => f x*W x) ≤ᵐ[μ]
      (fun x => f x*Real.log (f x) + Real.exp (W x) - f x) := by
    filter_upwards [hp] with x hx
    rcases hx.eq_or_lt with h|h
    · simp [← h, (Real.exp_pos _).le]
    have hn := Real.add_one_le_exp (W x - Real.log (f x))
    rw [Real.exp_sub,Real.exp_log h,le_div_iff₀ h] at hn
    linarith
  have h := integral_mono_ae hw (show Integrable
      (fun x => f x*Real.log (f x) + Real.exp (W x) - f x) μ from (hi.add he).sub hf) hh
  have hs : Integrable (fun x => f x*Real.log (f x) + Real.exp (W x)) μ := hi.add he
  rw [integral_sub hs hf,integral_add hi he,h1] at h
  linarith

/-- Candidate scores can be correlated across the list. Only one exponential
    moment bound per candidate is needed. D is the list miss event. -/
theorem list_cost [IsProbabilityMeasure μ] (L : Finset ι) (W : Ω → ℝ) (V : ι → Ω → ℝ)
    (D : Set Ω) (hd : MeasurableSet D) (d b r : ℝ)
    (b0 : 0 ≤ b) (r0 : 0 ≤ r)
    (hcard : (L.card:ℝ) ≤ Real.exp b)
    (hw : Integrable W μ)
    (hv : ∀ i ∈ L, Integrable (fun x => Real.exp (V i x)) μ)
    (hex : ∀ i ∈ L, ∫ x, Real.exp (V i x) ∂μ ≤ 1)
    (hc : ∀ᵐ x ∂μ, W x ≤ 2*d)
    (hclose : ∀ᵐ x ∂μ, x ∉ D → ∃ i ∈ L, W x ≤ V i x + r) :
    (∫ x, W x ∂μ) ≤ b+r+(2*d+1)*μ.real D := by
  let S := fun x => ∑ i ∈ L, Real.exp (V i x)
  have hs : Integrable S μ := integrable_finsetSum _ hv
  have ha : (∫ x, S x ∂μ) ≤ Real.exp b := by
    unfold S
    rw [integral_finsetSum _ hv]
    exact (sum_le_sum hex).trans (by simpa using hcard)
  have hdiv := (div_le_one (Real.exp_pos b)).mpr ha
  have hD : Integrable (D.indicator (fun _ => (1:ℝ))) μ := (integrable_const _).indicator hd
  have hh : W ≤ᵐ[μ] (fun x => (b+r-1) + S x / Real.exp b +
      (2*d+1)* D.indicator (fun _ => (1:ℝ)) x) := by
    filter_upwards [hc,hclose] with x hcap hcl
    change W x ≤ (b+r-1) + S x / Real.exp b + (2*d+1)* D.indicator (fun _ => (1:ℝ)) x
    by_cases hx : x ∈ D
    · rw [Set.indicator_of_mem hx]
      have hn : 0 ≤ S x / Real.exp b := by unfold S; positivity
      linarith
    rw [Set.indicator_of_notMem hx]
    obtain ⟨i,hi,hit⟩ := hcl hx
    have hle : Real.exp (V i x) ≤ S x := single_le_sum
      (f:=fun j => Real.exp (V j x)) (fun _ _ => (Real.exp_pos _).le) hi
    have hn := Real.add_one_le_exp (V i x - b)
    rw [Real.exp_sub] at hn
    linarith [hn.trans (div_le_div_of_nonneg_right hle (Real.exp_pos b).le)]
  have hsub := hs.div_const (Real.exp b)
  have hp : Integrable (fun x => b+r-1 + S x / Real.exp b) μ :=
    (integrable_const _).add hsub
  have hi := hD.const_mul (2*d+1)
  have h := integral_mono_ae hw (show Integrable
    (fun x => (b+r-1) + S x / Real.exp b + (2*d+1)* D.indicator (fun _ => (1:ℝ)) x) μ
      from hp.add hi) hh
  rw [integral_add hp hi,integral_add (integrable_const _) hsub, integral_const,
    integral_div, integral_const_mul, integral_indicator hd, setIntegral_const] at h
  simp only [probReal_univ, smul_eq_mul, mul_one] at h
  linarith

theorem constant_miss {d k b r p w : ℝ} (hd : 1 ≤ d) (hp : 0 ≤ p)
    (hw : k*d ≤ w) (hc : w ≤ b+r+(2*d+1)*p)
    (hsize : b+r ≤ k*d/2) : k/6 ≤ p := by
  apply le_of_mul_le_mul_right _ (show 0 < d by linarith)
  nlinarith [mul_nonneg (sub_nonneg.mpr hd) hp]

theorem mix_gain {w a b d : ℝ} (hd : 0 ≤ d) (h : a*d ≤ w ∨ b*d ≤ w) :
    (min a b/2)*d ≤ (w+0)/2 := by
  rcases h with h|h
  · linarith [mul_le_mul_of_nonneg_right (min_le_left a b) hd]
  · linarith [mul_le_mul_of_nonneg_right (min_le_right a b) hd]


theorem short_list (l : ℕ) (b : ℝ) (hl : 2*(l:ℝ) ≤ b) :
    (∑ j ∈ range (l+1), (2:ℝ)^j) ≤ Real.exp b := by
  have he : ∀ n : ℕ, (∑ j ∈ range (n+1), (2:ℝ)^j) = 2^(n+1)-1 := by
    intro n
    induction n with
    | zero => norm_num
    | succ n ih =>
      rw [sum_range_succ,ih,pow_succ (2:ℝ) (n+1)]
      ring
  rw [he, pow_succ]
  calc
    _ ≤ ((2:ℝ)^l)^2 := by nlinarith [sq_nonneg ((2:ℝ)^l-1)]
    _ = ((2:ℝ)^2)^l := by rw [← pow_mul, ← pow_mul,Nat.mul_comm]
    _ ≤ (Real.exp 2)^l := by
      have ht := Real.add_one_le_exp 1
      have h2 : (2:ℝ)^2 ≤ Real.exp 2 := by
        rw [show (2:ℝ) = 1+1 by norm_num, Real.exp_add]
        nlinarith
      exact pow_le_pow_left₀ (by norm_num) h2 _
    _ ≤ _ := by rw [← Real.exp_natCast_mul,Real.exp_le_exp]; linarith

theorem branch_test {B C v R b d D L H t q : ℝ}
    (hB : 0 < B) (hb : 0 < b) (hv : 0 < v) (hR : 0 < R)
    (hgap : D/48 ≤ L) (hprior : H ≤ C*d)
    (hlocal : D ≤ 48*(C+1)*d → v*d ≤ t)
    (hq : q ≤ R*d) :
    let l := v/(b^2*R)
    2/B^2*d ≤ 2/B^2*(L-H) ∨
      v^2/(2*b^2*R)*d ≤ l*t - (2*b*l)^2/8*q := by
  intro l
  by_cases hh : D ≤ 48*(C+1)*d
  · right
    have hl : 0 < l := by unfold l; positivity
    refine le_trans (le_of_eq ?_) (sub_le_sub (mul_le_mul_of_nonneg_left (hlocal hh) hl.le)
      (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ (2*b*l)^2/8)))
    unfold l
    field_simp
    ring
  left
  exact mul_le_mul_of_nonneg_left (by linarith) (by positivity)

/-- Pointwise loss-of-resolution bound averaged in the true law. -/
theorem proxy_information (W V cost : Ω → ℝ) (L k d I : ℝ)
    (hw : Integrable W μ) (hv : Integrable V μ) (he : Integrable cost μ)
    (hc : ∀ᵐ x ∂μ, W x ≤ V x + L*cost x)
    (hgain : k*d ≤ ∫ x, W x ∂μ) (hi : (∫ x, V x ∂μ) ≤ I) :
    k*d ≤ I + L*(∫ x, cost x ∂μ) := by
  have h := integral_mono_ae hw (show Integrable
    (fun x => V x + L*cost x) μ from hv.add (he.const_mul _)) hc
  rw [integral_add hv (he.const_mul L),integral_const_mul] at h
  linarith


/-- Fixed roster. A prediction is a vector x, with possibly random and
    coordinate-dependent offsets. The list-miss event is defined externally
    so that measurability is explicit. The moment hypotheses are unconditional
    and follow from candidate_mgf on each conditional product law. -/
theorem output_list {J : Type*} [IsProbabilityMeasure μ]
    (I : Finset ι) (L : Finset J)
    (z g y : Ω → ι → ℝ) (h x : J → Ω → ι → ℝ)
    (D : Set Ω) (hD : MeasurableSet D)
    (k R : ℝ) (hk : 0 < k) (hR : 0 < R) (hd : 1 ≤ (I.card:ℝ))
    (hcard : (L.card:ℝ) ≤ Real.exp (k*I.card/4))
    (hz : ∀ᵐ w ∂μ, ∀ i ∈ I, |z w i| ≤ 2)
    (hc : ∀ᵐ w ∂μ, ∀ j ∈ L, ∀ i ∈ I,
      |g w i - h j w i| ≤ R*|y w i - x j w i|)
    (hclose : ∀ᵐ w ∂μ, w ∉ D → ∃ j ∈ L,
      (∑ i ∈ I, |y w i - x j w i|) ≤ k*I.card/(16*R))
    (hw : Integrable (fun w => totalScore I (z w) (g w)) μ)
    (hv : ∀ j ∈ L, Integrable (fun w => Real.exp (totalScore I (z w) (h j w))) μ)
    (hpos : k*I.card ≤ ∫ w, totalScore I (z w) (g w) ∂μ)
    (hex : ∀ j ∈ L, ∫ w, Real.exp (totalScore I (z w) (h j w)) ∂μ ≤ 1) :
    k/6 ≤ μ.real D := by
  have hcap : ∀ᵐ w ∂μ, totalScore I (z w) (g w) ≤ 2*I.card := by
    filter_upwards [hz] with w hw'
    exact (total_bounds I (z w) (g w) hw').2.2
  have hnear : ∀ᵐ w ∂μ, w ∉ D → ∃ j ∈ L,
      totalScore I (z w) (g w) ≤ totalScore I (z w) (h j w) + k*I.card/4 := by
    filter_upwards [hz,hc,hclose] with w hz' hc' hclose'
    intro wh
    obtain ⟨j,hj,hcost⟩ := hclose' wh
    refine ⟨j,hj,?_⟩
    rw [le_div_iff₀ (by positivity : 0 < 16*R)] at hcost
    linarith [total_shift I (z w) (g w) (h j w) (y w) (x j w) R hz' (hc' j hj)]
  have hfinal := list_cost L (fun w => totalScore I (z w) (g w))
    (fun j w => totalScore I (z w) (h j w)) D hD I.card (k*I.card/4) (k*I.card/4)
    (by positivity) (by positivity) hcard hw hv hex hcap hnear
  exact constant_miss hd (by positivity) hpos hfinal (by linarith)


/-- A single change of measure also gives an information-density tail.
    For messages, i is the log likelihood ratio against p(m|A), in nats. -/
theorem density_quantile [IsProbabilityMeasure μ] (W i : Ω → ℝ) (k d : ℝ)
    (hd : 1 ≤ d) (hk : 0 < k) (hw : Integrable W μ)
    (hm : Measurable i) (hpos : k*d ≤ ∫ x, W x ∂μ)
    (hcap : ∀ᵐ x ∂μ, W x ≤ 2*d)
    (hi : Integrable (fun x => Real.exp (W x - i x)) μ)
    (hex : (∫ x, Real.exp (W x - i x) ∂μ) ≤ 1) :
    k/6 ≤ μ.real {x | k*d/2 ≤ i x} := by
  let D := {x | k*d/2 ≤ i x}
  have hD : MeasurableSet D := measurableSet_le measurable_const hm
  have hp : 0 < d := by linarith
  have hc : ∀ᵐ x ∂μ, x ∉ D → ∃ j ∈ ({()} : Finset Unit),
      W x ≤ (fun (_ : Unit) (y : Ω) => W y - i y) j x + k*d/2 := by
    filter_upwards with x hx
    change ¬ k*d/2 ≤ i x at hx
    exact ⟨(),by simp,by linarith⟩
  have h := list_cost ({()} : Finset Unit) W (fun _ y => W y-i y) D hD d 0 (k*d/2)
    le_rfl (by positivity) (by simp) hw (fun _ _ => hi) (fun _ _ => hex) hcap hc
  exact constant_miss hd (by positivity) hpos h (by linarith)

/-- The change in the score is controlled by a capped distance, even if the proxy itself has no moments. -/
theorem capped_shift (I : Finset ι) (z g h x y : ι → ℝ) (L : ℝ)
    (hz : ∀ i ∈ I, |z i| ≤ 2)
    (hg : ∀ i ∈ I, |g i - h i| ≤ L*|x i-y i|) :
    totalScore I z g - totalScore I z h ≤
      min (4*L*(∑ i ∈ I, |x i-y i|)) (8*(I.card:ℝ)) := by
  exact le_min (by linarith [total_shift I z g h x y L hz hg])
    (by linarith [(total_bounds I z g hz).2.2,(total_bounds I z h hz).2.1])

/-- True-law to reference-law comparison. htransfer is the change of
    measure for the proxy score V. C is the capped pointwise distortion. -/
theorem proxy_KL (Q : Measure Ω)
    (W V C f : Ω → ℝ) (d k : ℝ)
    (hw : Integrable W μ) (hv : Integrable V μ) (hc : Integrable C μ)
    (hscore : ∀ᵐ x ∂μ, W x - V x ≤ C x)
    (hgain : k*d ≤ ∫ x, W x ∂μ)
    (hp : ∀ᵐ x ∂Q, 0 ≤ f x) (hf : Integrable f Q) (h1 : ∫ x, f x ∂Q = 1)
    (hfv : Integrable (fun x => f x*V x) Q)
    (htransfer : (∫ x, V x ∂μ) = ∫ x, f x*V x ∂Q)
    (he : Integrable (fun x => Real.exp (V x)) Q)
    (hi : Integrable (fun x => f x*Real.log (f x)) Q)
    (hex : ∫ x, Real.exp (V x) ∂Q ≤ 1) :
    k*d ≤ (∫ x, f x*Real.log (f x) ∂Q) + ∫ x, C x ∂μ := by
  have heq := variational f V hp hf h1 hfv he hi hex
  have hs : Integrable (fun x => W x - V x) μ := hw.sub hv
  have h := integral_mono_ae hs hc hscore
  rw [integral_sub hw hv,htransfer] at h
  linarith

end Dropout

#print axioms Dropout.exponential_gain
#print axioms Dropout.gain_cap
#print axioms Dropout.homogeneous_gain
#print axioms Dropout.local_gain
#print axioms Dropout.bounded_score
#print axioms Dropout.score_lipschitz
#print axioms Dropout.centered_score_mgf
#print axioms Dropout.total_bounds
#print axioms Dropout.total_shift
#print axioms Dropout.candidate_mgf
#print axioms Dropout.variational
#print axioms Dropout.list_cost
#print axioms Dropout.constant_miss
#print axioms Dropout.mix_gain
#print axioms Dropout.short_list
#print axioms Dropout.branch_test
#print axioms Dropout.proxy_information
#print axioms Dropout.output_list
#print axioms Dropout.density_quantile
#print axioms Dropout.capped_shift
#print axioms Dropout.proxy_KL
