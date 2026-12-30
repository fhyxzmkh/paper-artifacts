import HighInformation
import Paper.GaussianClaims
import Paper.GaussianSurvivalCalculus

/-!
# A faces-only sharp bound in the high-information regime

The normalized gain proof uses a single heat interpolation and sign flips.
See FaceSharp.lower and FaceSharp.upper for the final channel statements.
-/

/-! ## 1. Gaussian smoothing with positive residual variance -/
set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

open MeasureTheory Polynomial

/-- Gaussian-smoothed positive part of minus the second argument. -/
def heat (b z : ℝ) :=
  b * standardGaussianDensity (z/b) - z * gaussianSurvival (z/b)

lemma heat_major {b : ℝ} (hb : 0 < b) (z : ℝ) :
    max (-z) 0 ≤ heat b z := by
  let X₁ := realHermitePolynomial 1
  let f (x : ℝ) := b * X₁.eval x - z * 1
  have hx : Integrable (fun x => X₁.eval x) standardGaussian :=
    polynomialEval_integrable_gaussian X₁ 0 1
  have h1 : Integrable (fun _ => (1:ℝ)) standardGaussian := integrable_const _
  have hf : Integrable f standardGaussian := (hx.const_mul b).sub (h1.const_mul z)
  have hz : (∫ x, X₁.eval x ∂standardGaussian) = 0 := by
    rw [← gaussianShiftPolynomialFunctional_apply 0]
    unfold X₁
    rw [gaussianShiftPolynomialFunctional_hermite];norm_num
  have ht : (∫ x, f x ∂standardGaussian) = -z := by
    unfold f
    rw [integral_sub (hx.const_mul b) (h1.const_mul z),integral_const_mul,
      integral_const_mul,hz]
    simp
  let E := Ioi (z/b)
  have he : (∫ x, E.indicator f x ∂standardGaussian) = heat b z := by
    unfold E f
    rw [integral_indicator measurableSet_Ioi,integral_sub
      ((hx.const_mul b).integrableOn) ((h1.const_mul z).integrableOn),
      integral_const_mul,integral_const_mul]
    have hi := integral_realHermitePolynomial_succ_Ioi 0 (z/b)
    rw [realHermitePolynomial_zero,eval_one,mul_one] at hi
    unfold X₁ heat gaussianSurvival
    rw [hi]
  have g (x : ℝ) : E.indicator f x = max (f x) 0 := by
    by_cases h : x ∈ E
    · rw [indicator_of_mem h,max_eq_left]
      change z/b < x at h
      simp only [f,X₁,realHermitePolynomial_one,eval_X,mul_one]
      linarith only [(div_lt_iff₀ hb).mp h]
    · rw [indicator_of_notMem h,max_eq_right]
      change ¬z/b < x at h
      simp only [f,X₁,realHermitePolynomial_one,eval_X,mul_one]
      linarith only [(le_div_iff₀ hb).mp (le_of_not_gt h)]
  rw [← he]
  apply max_le
  · rw [← ht]
    exact integral_mono hf (hf.indicator measurableSet_Ioi) (fun x => by rw [g];exact le_max_left _ _)
  · exact integral_nonneg fun x => by rw [g];exact le_max_right _ _

lemma heat_deriv {b z : ℝ → ℝ} {db dz t : ℝ} (hb : HasDerivAt b db t)
    (hz : HasDerivAt z dz t) (h : b t ≠ 0) :
    HasDerivAt (fun u => heat (b u) (z u))
      (db * standardGaussianDensity (z t/b t) - dz*gaussianSurvival (z t/b t)) t := by
  have he := hz.div hb h
  have hφ := (hasDerivAt_standardGaussianDensity _).comp t he
  have hS := (hasDerivAt_gaussianSurvival _).comp t he
  have hg := (hb.mul hφ).sub (hz.mul hS)
  convert hg using 1
  · rfl
  · simp only [Function.comp_apply,Pi.div_apply]
    field_simp
    ring

def width (r v t : ℝ) := Real.sqrt (r^2+(1-t^2)*v)
lemma width_ge {v t : ℝ} (_hr : 0 < r) (hv : 0 ≤ v) (ht : t ∈ Icc (0:ℝ) 1) :
    r ≤ width r v t := by
  unfold width
  apply Real.le_sqrt_of_sq_le
  have he := pow_le_pow_left₀ ht.1 ht.2 2
  rw [one_pow] at he
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr he) hv)

lemma path_deriv {v t : ℝ} (hr : 0 < r) (hv : 0 ≤ v) (ht : t ∈ Icc (0:ℝ) 1)
    (c x : ℝ) :
    HasDerivAt (fun u => heat (width r v u) (c-u*x))
      (x*gaussianSurvival ((c-t*x)/width r v t) -
        t*v/width r v t * standardGaussianDensity ((c-t*x)/width r v t)) t := by
  have h := hr.trans_le (width_ge hr hv ht)
  have hn : 0 < r^2+(1-t^2)*v := Real.sqrt_pos.mp h
  have g := (((((hasDerivAt_id' t).pow 2).const_sub 1).mul_const v).const_add (r^2)).sqrt hn.ne'
  have hb : HasDerivAt (width r v) (-(t*v/width r v t)) t := by
    convert g using 1
    · rfl
    · unfold width
      norm_num
      ring
  have hz : HasDerivAt (fun u => c-u*x) (-x) t := by
    simpa using (((hasDerivAt_id' t).mul_const x).const_sub c)
  convert heat_deriv hb hz h.ne' using 1
  ring

#print axioms heat_major
#print axioms path_deriv
end FaceSharp
end

/-! ## 2. A quantitative one-coordinate flip estimate -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

lemma unit_slope (f g : ℝ → ℝ) (h : ∀ x ∈ Icc (0:ℝ) 1, HasDerivAt f (g x) x) :
    ∃ t ∈ Ioo (0:ℝ) 1, g t = f 1 - f 0 := by
  have hc : ContinuousOn f (Icc (0:ℝ) 1) := fun x hx =>
    (h x hx).continuousAt.continuousWithinAt
  simpa only [sub_zero,div_one] using
    exists_hasDerivAt_eq_slope f g zero_lt_one hc (fun x hx => h x (Ioo_subset_Icc_self hx))

lemma survival_error (z e : ℝ) :
    |gaussianSurvival z - gaussianSurvival (z+e) - e*standardGaussianDensity z| ≤ e^2 := by
  obtain ⟨u,hu,h⟩ := unit_slope (fun t => gaussianSurvival (z+t*e))
    (fun t => -standardGaussianDensity (z+t*e)*e) (by
      intro t _
      simpa only [Function.comp_def,one_mul] using
        ((hasDerivAt_gaussianSurvival _).comp t (((hasDerivAt_id' t).mul_const e).const_add z)))
  simp only [one_mul,zero_mul,add_zero] at h
  have a := lipschitz_standardGaussianDensity.dist_le_mul (z+u*e) z
  have b : |standardGaussianDensity (z+u*e) - standardGaussianDensity z| ≤ |u*e| := by
    simpa [Real.dist_eq] using a
  rw [abs_mul,abs_of_pos hu.1] at b
  have g := b.trans (mul_le_of_le_one_left (abs_nonneg _) hu.2.le)
  have eq : gaussianSurvival z - gaussianSurvival (z+e) - e*standardGaussianDensity z =
      (standardGaussianDensity (z+u*e) - standardGaussianDensity z)*e := by linarith only [h]
  rw [eq,abs_mul]
  exact (mul_le_mul_of_nonneg_right g (abs_nonneg _)).trans_eq (by rw [← sq,sq_abs])

lemma flip_error {b t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hb : r ≤ b)
    (z a : ℝ) :
    a*(gaussianSurvival z - gaussianSurvival (z+2*t*a/b)) ≤
      2*(t*a^2/b*standardGaussianDensity z) + 4*|a|^3/r^2 := by
  have hb' := hr.trans_le hb
  let e := 2*t*a/b
  have h := mul_le_mul_of_nonneg_left (survival_error z e) (abs_nonneg a)
  rw [← abs_mul] at h
  have g : |a| * e^2 ≤ 4*|a|^3/r^2 := by
    have he : |e| ≤ 2*|a|/r := by
      unfold e
      rw [abs_div,abs_mul,abs_mul,abs_of_pos hb',abs_of_nonneg ht.1,abs_of_pos (by norm_num : (0:ℝ)<2)]
      exact (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by norm_num) ht.2) (abs_nonneg a)) hb'.le).trans
        (div_le_div_of_nonneg_left (by positivity) hr hb)
    have hh := pow_le_pow_left₀ (abs_nonneg _) he 2
    rw [sq_abs] at hh
    exact (mul_le_mul_of_nonneg_left hh (abs_nonneg a)).trans_eq (by ring)
  have k := (le_abs_self _).trans (h.trans g)
  have m : a*(e*standardGaussianDensity z) =
      2*(t*a^2/b*standardGaussianDensity z) := by unfold e;ring
  linarith only [k,m]

def lin (a : Fin T → ℝ) (x : Row T) := ip a (Positive.signs x)

lemma flipped (a : Fin T → ℝ) (i : Fin T) (x : Row T) :
    lin a (flipEquiv i x) = lin a x - 2*(a i*sign (x i)) := by
  have e (j : Fin T) : a j * sign (flipEquiv i x j) =
      a j * sign (x j) - (if j = i then 2*(a i*sign (x i)) else 0) := by
    by_cases h : j=i
    · subst j
      cases hx : x i <;> simp [flipEquiv,Spectral.flipAt,hx,sign] <;> ring
    simp [flipEquiv,Spectral.flipAt,h]
  simp only [lin,ip,Positive.signs,e,Finset.sum_sub_distrib,Fintype.sum_ite_eq']

lemma paired (a : Fin T → ℝ) (i : Fin T) {b t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hb : r ≤ b) (c : ℝ) :
    (∑ x, a i*sign (x i) * gaussianSurvival ((c-t*lin a x)/b)) ≤
      ∑ x, (t*(a i)^2/b * standardGaussianDensity ((c-t*lin a x)/b) +
        2*|a i|^3/r^2) := by
  let f (x : Row T) := a i*sign (x i)*gaussianSurvival ((c-t*lin a x)/b)
  have e (x : Row T) : f x + f (flipEquiv i x) ≤
      2*(t*(a i)^2/b * standardGaussianDensity ((c-t*lin a x)/b) + 2*|a i|^3/r^2) := by
    have h := flip_error ht hr hb ((c-t*lin a x)/b) (a i*sign (x i))
    rw [abs_mul,absS,mul_one,mul_pow,show sign (x i)^2 = 1 by cases x i <;> norm_num [sign],mul_one] at h
    have he : sign (flipEquiv i x i) = -sign (x i) := by
      cases hx : x i <;> simp [flipEquiv,Spectral.flipAt,hx,sign]
    unfold f
    rw [flipped,he,show (c-t*(lin a x-2*(a i*sign (x i))))/b =
      (c-t*lin a x)/b + 2*t*(a i*sign (x i))/b by ring]
    linear_combination h
  have g := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => e x)
  rw [Finset.sum_add_distrib,Equiv.sum_comp (flipEquiv i) f,← Finset.mul_sum] at g
  unfold f at g
  linarith only [g]

#print axioms paired
end FaceSharp
end

/-! ## 3. Interpolation for a weighted sum of independent signs -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}


def rate (r : ℝ) (a : Fin T → ℝ) := ∑ i, 2*|a i|^3/r^2

lemma derivative_bound (a : Fin T → ℝ) {b t : ℝ}
    (ht : t ∈ Icc (0:ℝ) 1) (hr : 0 < r) (hb : r ≤ b) (c : ℝ) :
    (∑ x, (lin a x * gaussianSurvival ((c-t*lin a x)/b) -
      t*norm2 a/b*standardGaussianDensity ((c-t*lin a x)/b))) ≤
      cubeSize T * rate r a := by
  let u := fun x => gaussianSurvival ((c-t*lin a x)/b)
  let v := fun x => standardGaussianDensity ((c-t*lin a x)/b)
  have he (x : Row T) : lin a x * u x = ∑ i, a i * sign (x i) * u x := by
    simp only [lin,ip,Positive.signs,Finset.sum_mul]
  have hf (x : Row T) :
      ∑ i, (t*(a i)^2/b * v x + 2*|a i|^3/r^2) = t*norm2 a/b * v x + rate r a := by
    rw [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.sum_div,← Finset.mul_sum]
    rfl
  have hh := Finset.sum_le_sum (s:=Finset.univ) (fun i _ => paired a i ht hr hb c)
  change (∑ i, ∑ x, a i*sign (x i)*u x) ≤ ∑ i, ∑ x, (t*(a i)^2/b*v x+2*|a i|^3/r^2) at hh
  conv_lhs at hh => rw [Finset.sum_comm]
  conv_rhs at hh => rw [Finset.sum_comm]
  simp only [← he,hf,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,nsmul_eq_mul] at hh
  rw [Finset.sum_sub_distrib]
  unfold u v at hh
  unfold cubeSize
  linarith only [hh]

theorem positive_part (hr : 0 < r) (a : Fin T → ℝ) (c : ℝ) :
    (∑ x, max (lin a x-c) 0) ≤
      cubeSize T * (heat (Real.sqrt (r^2+norm2 a)) c + rate r a) := by
  let b := width r (norm2 a)
  let F (t : ℝ) := ∑ x, heat (b t) (c-t*lin a x)
  let G (t : ℝ) := ∑ x, (lin a x * gaussianSurvival ((c-t*lin a x)/b t) -
      t*norm2 a/b t * standardGaussianDensity ((c-t*lin a x)/b t))
  have hn := nn_norm a
  have hd : ∀ t ∈ Icc (0:ℝ) 1, HasDerivAt F (G t) t := by
    intro t ht
    exact HasDerivAt.fun_sum (fun x _ => path_deriv hr hn ht c (lin a x))
  obtain ⟨t,ht,he⟩ := unit_slope F G hd
  have ht' := Ioo_subset_Icc_self ht
  have hu : G t ≤ cubeSize T * rate r a :=
    derivative_bound a ht' hr (width_ge hr hn ht') c
  have h0 : F 0 = cubeSize T * heat (Real.sqrt (r^2+norm2 a)) c := by
    simp [F,b,width,cubeSize]
  have h1 : (∑ x, max (lin a x-c) 0) ≤ F 1 := by
    apply Finset.sum_le_sum
    intro x _
    have hb : 0 < b 1 := hr.trans_le (width_ge hr hn (right_mem_Icc.mpr zero_le_one))
    simpa only [one_mul,neg_sub] using heat_major hb (c-1*lin a x)
  linarith only [hu,h0,h1,he]

lemma rate_le {δ : ℝ} (a : Fin T → ℝ) (h : ∀ i, |a i| ≤ δ) (r : ℝ) :
    rate r a ≤ (2*δ/r^2) * norm2 a := by
  unfold norm2 rate
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [div_mul_eq_mul_div,← sq_abs (a i)]
  apply div_le_div_of_nonneg_right _ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_right (h i) (sq_nonneg |a i|)]

#print axioms positive_part
end FaceSharp
end

/-! ## 4. Posterior envelope at the first Gaussian root -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

lemma bracket {b : ℝ} (hb : 0 < b) (hM : gaussianFirstResidual R M = 0) :
    (R-1)*heat b (b*M) = b*M := by
  unfold heat
  rw [mul_div_cancel_left₀ _ hb.ne']
  unfold gaussianFirstResidual at hM
  linear_combination b * hM

lemma lin_zero (a : Fin T → ℝ) : ∑ x, lin a x = 0 := by
  apply rev_zero
  intro x
  simp [lin,ip,Positive.signs,neg_s,Finset.sum_neg_distrib]

lemma raw_envelope (a : Fin T → ℝ) (w : Row T → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hR : ∀ x y, w x ≤ R*w y) (c : ℝ) :
    ∃ m : ℝ, 0 ≤ m ∧ m*cubeSize T ≤ ∑ x, w x ∧
      (∑ x, w x * lin a x) ≤ c*(∑ x, w x) +
      m*((R-1)*(∑ x, max (lin a x-c) 0)-cubeSize T*c) := by
  obtain ⟨z,_,hz⟩ := Finset.exists_min_image Finset.univ w Finset.univ_nonempty
  let m := w z
  have lo (x : Row T) : m ≤ w x := hz x (Finset.mem_univ _)
  have hi (x : Row T) : w x ≤ R*m := hR x z
  have hm := Finset.sum_le_sum (s:=Finset.univ) (fun x _ => lo x)
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_comm] at hm
  refine ⟨m,hw z,hm,?_⟩
  have e (x : Row T) : w x*lin a x ≤
      c*w x + m*lin a x - m*c + (m*(R-1))*max (lin a x-c) 0 := by
    rcases le_total (lin a x-c) 0 with h|h
    · rw [max_eq_right h]
      nlinarith only [mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr (lo x)) h]
    rw [max_eq_left h]
    nlinarith only [mul_nonneg (sub_nonneg.mpr (hi x)) h]
  refine (Finset.sum_le_sum (s:=Finset.univ) fun x _ => e x).trans_eq ?_
  simp only [Finset.sum_add_distrib,Finset.sum_sub_distrib,← Finset.mul_sum,lin_zero,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,cubeSize]
  ring

def scale (r : ℝ) (a : Fin T → ℝ) := Real.sqrt (r^2+norm2 a)

theorem tilted (a : Fin T → ℝ) (w : Row T → ℝ) (hw : ∀ x, 0 ≤ w x)
    (hp : ∀ x y, w x ≤ R*w y) (hR : 1 ≤ R) (hM : gaussianFirstResidual R M = 0)
    (hr : 0 < r) :
    ∑ x, w x * lin a x ≤ (∑ x, w x) * (scale r a*M + (R-1)*rate r a) := by
  let b := scale r a
  have hb : 0 < b := by
    have hv := nn_norm a
    unfold b scale
    positivity
  have hu : 0 ≤ R-1 := sub_nonneg.mpr hR
  have hrate : 0 ≤ rate r a := Finset.sum_nonneg fun _ _ => by positivity
  obtain ⟨m,hm,hm',he⟩ := raw_envelope a w hw hp (b*M)
  have h := mul_le_mul_of_nonneg_left (positive_part hr a (b*M)) hu
  have g : (R-1) * (∑ x, max (lin a x-b*M) 0) - cubeSize T*(b*M) ≤
      cubeSize T * ((R-1)*rate r a) := by
    change (R-1) * _ ≤ (R-1)*(cubeSize T*(heat b (b*M)+rate r a)) at h
    linarith only [h,congrArg (fun u => cubeSize T * u) (bracket hb hM)]
  have k := (mul_le_mul_of_nonneg_left g hm).trans
    ((mul_assoc m _ _).symm.le.trans
      (mul_le_mul_of_nonneg_right hm' (mul_nonneg hu hrate)))
  change _ ≤ _ * (b*M + _)
  linarith only [he,k]

theorem posterior (hp : PureLDP Q ε) (he : 0 < ε) (a : Fin T → ℝ)
    (y : Row T) (hr : 0 < r) :
    ∑ x, Q.weight x y * lin a x ≤
      (cubeSize T * P Q y) * (scale r a*gaussianMomentValue ε 1 + (Real.exp ε-1)*rate r a) := by
  have hc : 0 < cubeSize T := cardPos T
  have hw : (∑ x, Q.weight x y) = cubeSize T * P Q y := by
    unfold P uniformAverage cubeSize
    exact (mul_div_cancel₀ _ hc.ne').symm
  rw [← hw]
  exact tilted a (fun x => Q.weight x y) (fun x => Q.nonneg x y) (fun x z => hp x z y)
    (Real.one_le_exp_iff.mpr he.le)
    ((gaussianFirstResidual_eq_zero_iff_momentValue he _).mpr rfl) hr

#print axioms posterior
end FaceSharp
end

/-! ## 5. Projected coefficients on cube faces -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

def mesh (T : ℕ) (γ K : ℝ) :=
  (1/Real.sqrt T + 1/Real.sqrt K) / Real.sqrt (γ/2)

lemma row_bound (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (i : Fin T) (y : Row T) :
    |ip (H Q K i) (Positive.signs y)| ≤ 1 + Real.sqrt T / Real.sqrt K := by
  have hk' : 0 < K := by linarith
  let a := fun j => (if j=i then 1 else 0) - H Q K i j
  have h : norm2 a ≤ 1/K := residual_row hf hg hk' i
  have e : norm2 (Positive.signs y) = (T:ℝ) := by
    have u (j : Fin T) : (Positive.signs y j)^2 = 1 := by
      unfold Positive.signs;cases y j <;> norm_num [sign]
    simp [norm2,u]
  have cs : ip a (Positive.signs y)^2 ≤ norm2 a * norm2 (Positive.signs y) :=
    Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (Positive.signs y)
  have h' : |ip a (Positive.signs y)| ≤ Real.sqrt T / Real.sqrt K := by
    apply le_of_sq_le_sq _ (by positivity)
    rw [sq_abs,div_pow,Real.sq_sqrt (Nat.cast_nonneg T),Real.sq_sqrt hk'.le]
    rw [e] at cs
    exact cs.trans ((mul_le_mul_of_nonneg_right h (Nat.cast_nonneg T)).trans_eq (by ring))
  have ha : ip a (Positive.signs y) = sign (y i) - ip (H Q K i) (Positive.signs y) := by
    simp [ip,a,sub_mul,Finset.sum_sub_distrib,Positive.signs,ite_mul]
  have he := abs_sub (sign (y i)) (ip a (Positive.signs y))
  rw [show sign (y i) - ip a (Positive.signs y) = ip (H Q K i) (Positive.signs y)
    by rw [ha];ring,absS] at he
  exact he.trans (add_le_add le_rfl h')

theorem small_coeff (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K)
    (y : Row T) (i : Fin T) : |proxy Q K 1 y i| ≤ mesh T γ K := by
  have ht : 0 < (T:ℝ) := by exact_mod_cast (Fin.pos i)
  have hk' : 0 < K := by linarith
  have hd := pos_d hf hg hk i
  rw [proxy,abs_mul,abs_of_pos (by positivity : 0 < 1/Real.sqrt T),
    abs_div,abs_of_pos (Real.sqrt_pos.mpr hd),← mul_div_assoc]
  unfold mesh
  refine (div_le_div_of_nonneg_left (by positivity)
    (Real.sqrt_pos.mpr (show 0 < γ/2 by positivity)) (Real.sqrt_le_sqrt (bounds hf hg hk i).1)).trans ?_
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  refine (mul_le_mul_of_nonneg_left (row_bound hf hg hk i y) (by positivity :
    0 ≤ 1/Real.sqrt T)).trans_eq ?_
  field_simp

theorem average_energy (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (ht : 0 < T) :
    ∑ y, P Q y * norm2 (proxy Q K 1 y) = 1 := by
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  have e (i : Fin T) : ∑ y, P Q y * (proxy Q K 1 y i)^2 = 1/(T:ℝ) := by
    apply (eq_div_iff h.ne').mpr
    rw [mul_comm]
    have p := proxy_pair Q K 1 i i
    rw [corr,Real.mul_self_sqrt (pos_d hf hg hk i).le,
      show low Q K i i = Spectral.d Q K i from rfl,div_self (pos_d hf hg hk i).ne',one_pow,mul_one] at p
    simpa only [Ridge.inner,sq] using p
  simp only [norm2,Finset.mul_sum]
  rw [Finset.sum_comm]
  simp only [e,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  field_simp

theorem projected_identity (hc : Calibrated Q μ) (K : ℝ) (ht : 0 < T) :
    (∑ x : Row T, ∑ y, Q.weight x y * lin (proxy Q K 1 y) x) =
      cubeSize T * ((∑ i, H Q K i i * q Q K μ i)/(T:ℝ)) := by
  let u (i : Fin T) := (1/Real.sqrt T)/Real.sqrt (Spectral.d Q K i)
  have he (x y : Row T) : lin (proxy Q K 1 y) x =
      ∑ i, u i * sign (x i) * ip (H Q K i) (Positive.signs y) := by
    unfold lin ip
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold proxy u ip Positive.signs
    ring
  simp_rw [he]
  rw [projected_gain Q hc (H Q K) u,Finset.sum_div]
  have h : 0 < (T:ℝ) := by exact_mod_cast ht
  unfold cubeSize
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  unfold u q
  have e : 1 / Real.sqrt T = Real.sqrt T / (T:ℝ) := by
    rw [div_eq_div_iff (by positivity) h.ne',one_mul,Real.mul_self_sqrt h.le]
  rw [e]
  ring

#print axioms projected_identity
#print axioms small_coeff
#print axioms average_energy
end FaceSharp
end

/-! ## 6. Finite normalized gain inequality -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}

lemma scale_bound (a : Fin T → ℝ) (r : ℝ) :
    scale r a ≤ (1+r^2+norm2 a)/2 := by
  have h := nn_norm a
  have he := Real.sq_sqrt (show 0 ≤ r^2+norm2 a by positivity)
  unfold scale
  nlinarith only [he,sq_nonneg (Real.sqrt (r^2+norm2 a)-1)]

lemma average_scale (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (ht : 0 < T) (r : ℝ) :
    ∑ y, P Q y * scale r (proxy Q K 1 y) ≤ 1+r^2/2 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left
    (scale_bound (proxy Q K 1 y) r) (show 0 ≤ P Q y from uniformAverage_nonneg Q y))).trans_eq ?_
  simp only [← mul_div_assoc,mul_add,← Finset.sum_div,Finset.sum_add_distrib,
    ← Finset.sum_mul,High.total,average_energy hf hg hk ht]
  ring

lemma average_rate (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (ht : 0 < T) (r : ℝ) :
    ∑ y, P Q y * rate r (proxy Q K 1 y) ≤ 2*mesh T γ K/r^2 := by
  refine (Finset.sum_le_sum (s:=Finset.univ) (fun y _ => mul_le_mul_of_nonneg_left
    (rate_le (proxy Q K 1 y) (small_coeff hf hg hk y) r)
    (show 0 ≤ P Q y from uniformAverage_nonneg Q y))).trans_eq ?_
  simp_rw [mul_left_comm (P Q _) (2*mesh T γ K/r^2)]
  rw [← Finset.mul_sum,average_energy hf hg hk ht,mul_one]

lemma projected_upper (he : 0 < ε) (hp : PureLDP Q ε) (hc : Calibrated Q μ)
    (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (ht : 0 < T) (hr : 0 < r) :
    (∑ i, H Q K i i * q Q K μ i)/(T:ℝ) ≤
      (1+r^2/2)*gaussianMomentValue ε 1 + (Real.exp ε-1)*(2*mesh T γ K/r^2) := by
  let M := gaussianMomentValue ε 1
  have hm : 0 < M := (gaussianMomentValue_positive_attained he (by decide : 0 < 1)).1
  have hu := Finset.sum_le_sum (s:=Finset.univ)
    (fun y _ => posterior hp he (proxy Q K 1 y) y hr)
  conv_lhs at hu => rw [Finset.sum_comm,projected_identity hc K ht]
  apply le_of_mul_le_mul_left _ (show 0 < cubeSize T from cardPos T)
  refine hu.trans ?_
  have e (y : Row T) : cubeSize T * P Q y *
      (scale r (proxy Q K 1 y)*M + (Real.exp ε-1)*rate r (proxy Q K 1 y)) =
      cubeSize T * ((P Q y*scale r (proxy Q K 1 y))*M +
        (Real.exp ε-1)*(P Q y*rate r (proxy Q K 1 y))) := by ring
  change (∑ y, cubeSize T * P Q y *
      (scale r (proxy Q K 1 y)*M + (Real.exp ε-1)*rate r (proxy Q K 1 y))) ≤ _
  simp only [e,← Finset.mul_sum,Finset.sum_add_distrib,← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mul_le_mul_of_nonneg_right (average_scale hf hg hk ht r) hm.le)
    (mul_le_mul_of_nonneg_left (average_rate hf hg hk ht r)
      (sub_nonneg.mpr (Real.one_le_exp_iff.mpr he.le)))) (cardPos T).le

/-- Finite upper bound with no integrability condition on the spectrum. -/
theorem normalized_finite (he : 0 < ε) (hp : PureLDP Q ε) (hc : Calibrated Q μ)
    (hf : Faces Q γ) (hg : 0 < γ) (hk : 2 ≤ K) (ht : 0 < T) (hr : 0 < r) :
    (1-1/K)*((∑ i, q Q K μ i)/(T:ℝ)) ≤
      (1+r^2/2)*gaussianMomentValue ε 1 + (Real.exp ε-1)*(2*mesh T γ K/r^2) := by
  refine le_trans ?_ (projected_upper he hp hc hf hg hk ht hr)
  rw [← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (Nat.cast_nonneg _)
  refine Finset.sum_le_sum fun i _ => mul_le_mul_of_nonneg_right
    (proj_ge hf hg (by linarith : 0 < K) i) ?_
  exact div_nonneg (mul_nonneg (Real.sqrt_nonneg _) (hc i).1.le) (Real.sqrt_nonneg _)

#print axioms normalized_finite
end FaceSharp
end

/-! ## 7. Ordered limits and the sharp high-information theorem -/

set_option autoImplicit false
set_option maxHeartbeats 1650000
noncomputable section
open Paper Sprint Positive Spectral High Filter Topology Set
namespace FaceSharp
variable {T : ℕ} {Q : Channel T} {γ ε K r M R c : ℝ} {μ : Fin T → ℝ}


lemma room {c M : ℝ} (hc : M < c) :
    ∃ r : ℝ, 0 < r ∧ (1+r^2/2)*M < c := by
  have h : ∀ᶠ r : ℝ in 𝓝 (0:ℝ), (1+r^2/2)*M < c :=
    (show ContinuousAt (fun r : ℝ => (1+r^2/2)*M) 0 by fun_prop).eventually
      (gt_mem_nhds (by simpa using hc))
  exact ((show ∀ᶠ r in 𝓝[>] (0:ℝ), 0 < r from self_mem_nhdsWithin).and
    (h.filter_mono nhdsWithin_le_nhds)).exists

lemma mesh_limits {t : ℕ → ℕ} (ht : Tendsto t atTop atTop)
    (ε γ M c : ℝ) (hr : (1+r^2/2)*M < c) :
    ∀ᶠ K : ℝ in atTop, ∀ᶠ j in atTop,
      (1+r^2/2)*M + (Real.exp ε-1)*(2*mesh (t j) γ K/r^2) < (1-1/K)*c := by
  let F (x y : ℝ) := (1+r^2/2)*M +
    (Real.exp ε-1)*(2*((x+y)/Real.sqrt (γ/2))/r^2)
  have hK : Tendsto (fun k : ℝ => 1/Real.sqrt k) atTop (𝓝 0) :=
    Real.tendsto_sqrt_atTop.const_div_atTop _
  have h1 := (show ContinuousAt (F 0) 0 by unfold F; fun_prop).tendsto.comp hK
  have h2 : Tendsto (fun k : ℝ => (1-1/k)*c) atTop (𝓝 ((1-0)*c)) :=
    ((tendsto_const_nhds (x:=(1:ℝ))).sub
      ((show Tendsto (fun k : ℝ => k) atTop atTop from Filter.tendsto_id).const_div_atTop 1)).mul_const c
  have hh : F 0 0 < (1-0)*c := by simpa [F] using hr
  filter_upwards [h1.eventually_lt h2 hh] with K hk
  have hj : Tendsto (fun j => 1/Real.sqrt (t j:ℝ)) atTop (𝓝 0) :=
    hK.comp (tendsto_natCast_atTop_atTop.comp ht)
  have h3 := (show ContinuousAt (fun x => F x (1/Real.sqrt K)) 0 by unfold F;fun_prop).tendsto.comp hj
  exact h3.eventually (gt_mem_nhds hk)

section
variable {t N : ℕ → ℕ} {p : ∀ j, Channel (t j)} {m : ∀ j, Fin (t j) → ℝ} {k : ℕ}

theorem normalized_one (he : 0 < ε) (hg : 0 < γ)
    (ht : ∀ j, 0 < t j) (ht' : Tendsto t atTop atTop)
    (hp : ∀ j, PureLDP (p j) ε) (hc : ∀ j, Calibrated (p j) (m j))
    (hf : ∀ᶠ j in atTop, Faces (p j) γ) :
    GainBound p m (gaussianMomentValue ε 1) := by
  intro c h
  obtain ⟨r,hr,hu⟩ := room h
  filter_upwards [eventually_ge_atTop (2:ℝ),mesh_limits ht' ε γ _ c hu] with K hk he'
  filter_upwards [hf,he'] with j hj hj'
  have h0 : 0 < K := by linarith
  exact lt_of_mul_lt_mul_left
    ((normalized_finite he (hp j) (hc j) hj hg hk (ht j) hr).trans_lt hj')
    (sub_nonneg.mpr ((div_le_iff₀ h0).mpr (by linarith)))

lemma same_value (he : 0 < ε) (hk : k = 1 ∨ k = 2) :
    gaussianMomentValue ε k = gaussianMomentValue ε 1 := by
  rcases hk with rfl|rfl
  · rfl
  · exact (gaussianMomentValue_adjacent_orders he (show Odd 1 from odd_one)).1.symm

/-- No leakage hypothesis, spectral-tail hypothesis or fourth-moment
hypothesis is used in the lower bound at either of the first two orders. -/
theorem lower (he : 0 < ε) (hg : 0 < γ) (hg' : γ ≤ 1) (hk : k = 1 ∨ k = 2)
    (ht : ∀ j, 0 < t j) (hn : Tendsto N atTop atTop) (ht' : Tendsto t atTop atTop)
    (hp : ∀ j, PureLDP (p j) ε) (hc : ∀ j, ∃ m, Calibrated (p j) m)
    (hf : ∀ᶠ j in atTop, Faces (p j) γ)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0)) :
    ((1/(4*(gaussianMomentValue ε k)^2):ℝ):EReal) ≤
      liminf (fun j => (((N j:ℝ)/t j * jointRisk (N j) (p j) : ℝ):EReal)) atTop := by
  rw [same_value he hk]
  choose m hm using hc
  have ha := High.construct he hg hg' (gaussianMomentValue_positive_attained he
    (by decide : 0 < 1)).1 ht hn hp hm hf hr (normalized_one he hg ht ht' hp hm hf)
  exact Comparison.sharp_lower he hg hg' (by decide : 1 ≤ 1) hn ht' .highInformation hr hp
    (fun _ => hf) ha

/-- With the matching order-two masks even the tighter static and feedback
targets at order two are compatible with the unrestricted lower constant. -/
theorem upper (he : 0 < ε) (hk : k = 1 ∨ k = 2) (hpos : ∀ j, 0 < N j ∧ 0 < t j)
    (hn : Tendsto N atTop atTop) (ht : Tendsto t atTop atTop)
    (hr : Tendsto (aspectRatio N t) atTop (𝓝 0)) :
    ∃ q : ∀ j, MaskLaw (t j),
      (∀ j, PureLDP (q j).channel ε ∧ (∃ m, Calibrated (q j).channel m) ∧
        Faces (q j).channel 1) ∧
      StaticOrderTarget 2 N (fun j => D (q j).channel (N j)) ∧
      FeedbackOrderTarget 2 N (fun j => Dfb (q j) (N j)) ∧
      Tendsto (fun j => (N j:ℝ)/t j * jointRisk (N j) (q j).channel)
        atTop (𝓝 (1/(4*(gaussianMomentValue ε k)^2))) := by
  obtain ⟨q,hq,_,hD,hf,hL⟩ := High.high_upper he (by decide : 0 < 2) hpos hn ht hr
  rw [same_value he hk,← same_value (k:=2) he (.inr rfl)]
  exact ⟨q,fun j => ⟨(hq j).1,(hq j).2.1,(hq j).2.2.1⟩,hD,hf,hL⟩

end
#print axioms normalized_one
#print axioms lower
#print axioms upper
end FaceSharp
end

