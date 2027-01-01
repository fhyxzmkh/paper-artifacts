import Mathlib.Probability.Moments.SubGaussian
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
open MeasureTheory ProbabilityTheory Finset Filter
noncomputable section
namespace Dropout
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

/-- Binary words, including the unique empty word. -/
abbrev AuxWord := Σ l : ℕ, Fin (2^l)

def wordKL (μ : Measure Ω) (p : Ω → ℝ) :=
  ∫ x, p x * (Real.log (p x) - Real.log (∫ y, p y ∂μ)) ∂μ

theorem word_variational (p W : Ω → ℝ) (hp : ∀ᵐ x ∂μ, 0 ≤ p x)
    (hi : Integrable p μ)
    (hk : Integrable (fun x => p x * (Real.log (p x) - Real.log (∫ y, p y ∂μ))) μ)
    (hw : Integrable (fun x => p x * W x) μ)
    (he : Integrable (fun x => Real.exp (W x)) μ)
    (hb : (∫ x, Real.exp (W x) ∂μ) ≤ 1) :
    (∫ x, p x * W x ∂μ) ≤ wordKL μ p := by
  let q := ∫ x, p x ∂μ
  have hn : 0 ≤ q := integral_nonneg_of_ae hp
  rcases hn.eq_or_lt with hz|hq
  · have hzero := (integral_eq_zero_iff_of_nonneg_ae hp hi).mp hz.symm
    unfold wordKL
    apply le_of_eq
    apply integral_congr_ae
    filter_upwards [hzero] with x hx
    change p x = 0 at hx
    simp [hx]
  let K := fun x => p x * (Real.log (p x) - Real.log q)
  have hK : Integrable K μ := hk
  have sub : (fun x => p x * W x) ≤ᵐ[μ]
      fun x => K x + q * Real.exp (W x) - p x := by
    filter_upwards [hp] with x hx
    dsimp [K]
    rcases hx.eq_or_lt with h|h
    · rw [← h]
      simp [mul_nonneg hq.le (Real.exp_pos (W x)).le]
    have h1 := Real.add_one_le_exp (W x + Real.log q - Real.log (p x))
    rw [Real.exp_sub, Real.exp_add, Real.exp_log hq, Real.exp_log h, le_div_iff₀ h] at h1
    linarith
  have h := integral_mono_ae hw ((hK.add (he.const_mul q)).sub hi) sub
  rw [integral_sub' (hK.add (he.const_mul q)) hi, integral_add' hK (he.const_mul q),
    integral_const_mul] at h
  change _ ≤ ∫ x, K x ∂μ
  have h2 := mul_le_mul_of_nonneg_left hb hq.le
  change _ ≤ (∫ x, K x ∂μ) + q * (∫ x, Real.exp (W x) ∂μ) - q at h
  linarith

theorem word_upper (p : Ω → ℝ) (hp : ∀ᵐ x ∂μ, p x ∈ Set.Icc (0:ℝ) 1)
    (hi : Integrable p μ)
    (hk : Integrable (fun x => p x * (Real.log (p x) - Real.log (∫ y, p y ∂μ))) μ)
    (r : ℝ) (hr : 0 < r) (l : ℕ) :
    wordKL μ p ≤ (-Real.log r) * ((l:ℝ)*(∫ x, p x ∂μ)) + r^l - (∫ x, p x ∂μ) := by
  let q := ∫ x, p x ∂μ
  have base : wordKL μ p ≤ -Real.log q * q := by
    have h : (fun x => p x * (Real.log (p x) - Real.log q)) ≤ᵐ[μ]
        (fun x => -Real.log q * p x) := by
      filter_upwards [hp] with x hx
      have hz := mul_nonpos_of_nonneg_of_nonpos hx.1 (Real.log_nonpos hx.1 hx.2)
      linarith
    have hm := integral_mono_ae hk (hi.const_mul (-Real.log q)) h
    rw [integral_const_mul] at hm
    exact hm
  apply base.trans
  have hn : 0 ≤ q := integral_nonneg_of_ae (hp.mono fun _ h => h.1)
  change _ ≤ -Real.log r * ((l:ℝ)*q) + r^l - q
  rcases hn.eq_or_lt with hz|hq
  · rw [← hz]
    simp [pow_nonneg hr.le]
  have hh := Real.log_le_sub_one_of_pos (div_pos (pow_pos hr l) hq)
  rw [Real.log_div (pow_pos hr l).ne' hq.ne',Real.log_pow] at hh
  have h1 := mul_le_mul_of_nonneg_right hh hq.le
  rw [sub_mul, sub_mul, div_mul_cancel₀ _ hq.ne'] at h1
  linarith

theorem all_words (r : ℝ) (hr : 0 < r) (h : 2*r < 1) :
    HasSum (fun w : AuxWord => r^w.1) (1-2*r)⁻¹ := by
  let f := fun w : AuxWord => r^w.1
  have e : (fun l => ∑' i : Fin (2^l), f ⟨l,i⟩) = fun l : ℕ => (2*r)^l := by
    funext l
    simp [f,tsum_fintype,mul_pow]
  have a := hasSum_geometric_of_lt_one (by positivity) h
  have b : Summable f := by
    refine (summable_sigma_of_nonneg (f:=f) (fun _ => pow_nonneg hr.le _)).2 ⟨fun _ =>
      (hasSum_fintype _).summable, ?_⟩
    rw [e]
    exact a.summable
  have t := b.tsum_sigma
  rw [e,a.tsum_eq] at t
  exact t ▸ b.hasSum

variable [IsProbabilityMeasure μ]

/-- The KL sum is finite whenever the binary word has finite mean length.
    A reward W may depend on latent variables inside the public slice. -/
theorem word_sandwich (p W : AuxWord → Ω → ℝ) (r L G : ℝ)
    (hr : 0 < r) (hr' : 2*r < 1)
    (hp : ∀ m, ∀ᵐ x ∂μ, p m x ∈ Set.Icc (0:ℝ) 1)
    (hi : ∀ m, Integrable (p m) μ)
    (hk : ∀ m, Integrable (fun x => p m x *
        (Real.log (p m x) - Real.log (∫ y, p m y ∂μ))) μ)
    (hw : ∀ m, Integrable (fun x => p m x * W m x) μ)
    (he : ∀ m, Integrable (fun x => Real.exp (W m x)) μ)
    (hb : ∀ m, (∫ x, Real.exp (W m x) ∂μ) ≤ 1)
    (mass : HasSum (fun m => ∫ x, p m x ∂μ) 1)
    (length : HasSum (fun m => (m.1:ℝ) * ∫ x, p m x ∂μ) L)
    (gainSum : HasSum (fun m => ∫ x, p m x * W m x ∂μ) G) :
    Summable (fun m => wordKL μ (p m)) ∧
      G ≤ ∑' m, wordKL μ (p m) ∧
      (∑' m, wordKL μ (p m)) ≤ -Real.log r * L + (1-2*r)⁻¹ - 1 := by
  have nonneg (m : AuxWord) : 0 ≤ wordKL μ (p m) := by
    have hh := word_variational (μ:=μ) (p m) (fun _ => 0)
      ((hp m).mono fun _ h => h.1) (hi m) (hk m) (by simp) (by simp) (by simp)
    simpa using hh
  have tot := ((length.mul_left (-Real.log r)).add (all_words r hr hr')).sub mass
  have upper := fun m : AuxWord => word_upper (p m) (hp m) (hi m) (hk m) r hr m.1
  have summ := Summable.of_nonneg_of_le nonneg upper tot.summable
  refine ⟨summ,hasSum_le ?_ gainSum summ.hasSum,hasSum_le upper summ.hasSum tot⟩
  intro m
  exact word_variational (p m) (W m) ((hp m).mono fun _ h => h.1)
    (hi m) (hk m) (hw m) (he m) (hb m)


def wordWeight (k : ℝ) := k/(4+2*k)
def lengthRate (k : ℝ) := k/(2*(-Real.log (wordWeight k)))

theorem weight_facts (k : ℝ) (hk : 0 < k) :
    0 < wordWeight k ∧ 2*wordWeight k < 1 ∧
    (1-2*wordWeight k)⁻¹ - 1 = k/2 ∧ 0 < lengthRate k := by
  have den : 0 < 4+2*k := by linarith
  have ha : 0 < wordWeight k := div_pos hk den
  have hb : 2*wordWeight k < 1 := by
    unfold wordWeight
    rw [← mul_div_assoc,div_lt_iff₀ den]
    linarith
  refine ⟨ha,hb,?_,div_pos hk (mul_pos (by norm_num) (neg_pos.mpr
      (Real.log_neg ha (by linarith))))⟩
  have eq : 1-2*wordWeight k = 4/(4+2*k) := by
    unfold wordWeight
    field_simp
    ring
  rw [eq,inv_div]
  ring

theorem linear_length {k d I L : ℝ} (hk : 0 < k) (hd : 1 ≤ d)
    (low : k*d ≤ I)
    (high : I ≤ -Real.log (wordWeight k)*L+(1-2*wordWeight k)⁻¹-1) :
    lengthRate k * d ≤ L := by
  obtain ⟨ha,hb,eq,_⟩ := weight_facts k hk
  have pos := neg_pos.mpr (Real.log_neg ha (show wordWeight k < 1 by linarith))
  unfold lengthRate
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  nlinarith [mul_le_mul_of_nonneg_left hd hk.le]

end Dropout

#print axioms Dropout.word_variational
#print axioms Dropout.word_upper
#print axioms Dropout.all_words
#print axioms Dropout.word_sandwich
#print axioms Dropout.weight_facts
#print axioms Dropout.linear_length
