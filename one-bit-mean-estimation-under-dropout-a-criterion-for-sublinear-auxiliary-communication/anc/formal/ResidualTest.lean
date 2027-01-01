import Scales
import Count
import Difference
open MeasureTheory Finset
set_option maxHeartbeats 1800000
noncomputable section
namespace Dropout

/-- Count sensitivity at zero tilt and the ordinary forward difference
    share the same two branches, also for repeated directions. -/
def slope0 (p : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :=
  deriv (fun t => tilted p t xs h) 0

theorem slope_cons (p z : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :
    slope0 p (z::xs) h =
      p*slope0 p xs (fun r => h (r+1)) + (1-p)*slope0 p xs h
      - z*bern p xs.length (fun r => h (r+1)) + z*bern p xs.length h := by
  have ha := ((hasDerivAt_id' (0:ℝ)).mul_const z).const_sub p
  have h1 := (ha.mul (tilt_derivative p xs (fun r => h (r+1)))).add
    ((ha.const_sub 1).mul (tilt_derivative p xs h))
  unfold slope0
  refine h1.deriv.trans ?_
  simp only [at_zero, (tilt_derivative p xs _).deriv]
  ring

theorem trial_pair (p t : ℝ) (xs : List ℝ) (f g : ℝ → ℝ → ℝ) :
    trial p t xs (fun l d => p*f l d+(1-p)*g l d) =
    p*trial p t xs f+(1-p)*trial p t xs g := by
  induction xs generalizing f g with
  | nil => rfl
  | cons z xs ih =>
    simp only [trial]
    rw [← ih]
    congr 1
    funext l d
    ring

/-- Domination for every count table. The auxiliary affine expression
    a*L+b+c*D is carried through the product likelihood recursively. -/
theorem dual_trial {p : ℝ} (hp : 0 < p) (hq : p < 1)
    (t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) (a b c : ℝ)
    (g : ℝ → ℝ → ℝ) (k : ℝ)
    (hy : ∀ l d y : ℝ, (a*l+b+c*d)*y ≤ g l d + y^2/k) :
    a*tilted p t xs h + b*bern p xs.length h + c*slope0 p xs h ≤
    trial p t xs g + bern p xs.length (fun r => (h r)^2)/k := by
  induction xs generalizing h a b g with
  | nil =>
    have h0 : slope0 p [] h = 0 := by simp [slope0,tilted]
    simp only [h0, tilted, List.length_nil, bern, trial]
    linarith [hy 1 0 (h 0)]
  | cons z xs ih =>
    let h1 := fun r => h (r+1)
    let g1 := fun l d => g (l*(1+t*u p z)) (d+u p z)
    let g0 := fun l d => g (l*(1+t*v p z)) (d+v p z)
    have a1 := ih h1 (a*(1+t*u p z)) (b+c*u p z) g1 (by
      intro l d y
      unfold g1
      apply le_trans _ (hy _ _ _)
      exact le_of_eq (by ring))
    have a0 := ih h (a*(1+t*v p z)) (b+c*v p z) g0 (by
      intro l d y
      unfold g0
      apply le_trans _ (hy _ _ _)
      exact le_of_eq (by ring))
    have step := add_le_add (mul_le_mul_of_nonneg_left a1 hp.le)
      (mul_le_mul_of_nonneg_left a0 (sub_nonneg.mpr hq.le))
    have tr : trial p t (z::xs) g = p*trial p t xs g1 + (1-p)*trial p t xs g0 :=
      trial_pair p t xs g1 g0
    have hu : p*u p z = -z := by unfold u; field_simp
    have hv : (1-p)*v p z = z := by unfold v; field_simp
    rw [tr,slope_cons,List.length_cons,tilted,bern,bern]
    unfold h1 at step
    linear_combination step -
      (a*t*tilted p t xs (fun i => h (i+1)) + c*bern p xs.length (fun i => h (i+1)))*hu -
      (a*t*tilted p t xs h + c*bern p xs.length h)*hv

theorem score_young {p k t : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : 0 < k) (ht : 0 < t) (l d y : ℝ) :
    (-(2*(p-1/2)/t)*l+2*(p-1/2)/t+2*(p-1/2)*d)*y ≤
      (k/t^2)*(l-1-t*d)^2 + y^2/k := by
  have h : (p-1/2)^2 ≤ 1 := by nlinarith
  field_simp
  nlinarith [sq_nonneg (k*(l-1-t*d)+(p-1/2)*t*y),
    mul_le_mul_of_nonneg_right h (sq_nonneg (t*y))]

theorem trial_scale (p t : ℝ) (xs : List ℝ) (a : ℝ) (g : ℝ → ℝ → ℝ) :
    trial p t xs (fun l d => a*g l d) = a*trial p t xs g := by
  induction xs generalizing g with
  | nil => rfl
  | cons z xs ih =>
    simp only [trial]
    rw [← ih]
    congr 1
    funext l d
    ring

def countRemainder (p t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :=
  (p-1/2)*(slope0 p xs h - (tilted p t xs h-bern p xs.length h)/t)

theorem residual_point {p k t C : ℝ} (hp : 0 < p) (hq : p < 1)
    (hk : 0 < k) (ht : 0 < t) (hc : 0 ≤ C) (xs : List ℝ) (h : ℕ → ℝ)
    (hv : ∀ z ∈ xs, variance p z ≤ C)
    (small : 2*(xs.length:ℝ)*(C*t^2) ≤ 1) :
    2*countRemainder p t xs h ≤ k*((xs.length:ℝ)^2*C^2*t^2) +
      bern p xs.length (fun r => (h r)^2)/k := by
  have h1 := dual_trial hp hq t xs h _ _ _ _ k (score_young hp hq hk ht)
  have eq := trial_scale p t xs (k/t^2) (fun l d => (l-1-t*d)^2)
  rw [eq] at h1
  have h2 := mul_le_mul_of_nonneg_left (difference_L2 hp hq t C hc xs hv small) hk.le
  unfold countRemainder
  unfold diffErr at h2
  linear_combination h1 + h2


theorem remainder_cont (xs : List ℝ) (h : ℕ → ℝ) (t : ℝ) :
    Continuous (fun p => countRemainder p t xs h) := by
  have tilted_cont (zs : List ℝ) (g : ℕ → ℝ) :
      Continuous (fun p => tilted p t zs g) := by
    induction zs generalizing g with
    | nil => exact continuous_const
    | cons z zs ih =>
      simp only [tilted]
      exact ((continuous_id'.sub continuous_const).mul (ih _)).add
        ((continuous_const.sub (continuous_id'.sub continuous_const)).mul (ih _))
  unfold countRemainder slope0
  simp only [(tilt_derivative _ xs h).deriv]
  unfold deltaH
  exact (continuous_id'.sub continuous_const).mul
    ((continuous_const.mul ((bern_continuous _ _).sub (bern_continuous _ _))).sub
      (((tilted_cont _ _).sub (bern_continuous _ _)).div_const _))

def windowAvg (δ : ℝ) (f : ℝ → ℝ) :=
  (∫ p in Set.Ioc δ (1-δ), f p) / (1-2*δ)

theorem fine_projection {δ k t C err : ℝ} (hd : 0 < δ) (hd' : δ < 1/2)
    (hk : 0 < k) (ht : 0 < t) (hc : 0 ≤ C) (xs : List ℝ) (h : ℕ → ℝ)
    (hv : ∀ p ∈ Set.Ioc δ (1-δ), ∀ z ∈ xs, variance p z ≤ C)
    (small : 2*(xs.length:ℝ)*(C*t^2) ≤ 1)
    (signed : err = windowAvg δ (fun p => countRemainder p t xs h))
    (dom : windowAvg δ (fun p => bern p xs.length (fun r => (h r)^2))/k ≤ err) :
    err ≤ k*((xs.length:ℝ)^2*C^2*t^2) := by
  let g := fun p => countRemainder p t xs h
  let w := fun p => bern p xs.length (fun r => (h r)^2)
  let D := k*((xs.length:ℝ)^2*C^2*t^2)
  have h0 : 0 < 1-2*δ := by linarith
  have hg : IntegrableOn g (Set.Ioc δ (1-δ)) := (remainder_cont _ _ _).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self
  have hw : IntegrableOn w (Set.Ioc δ (1-δ)) := (bern_continuous _ _).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self
  have hD : IntegrableOn (fun _ => D) (Set.Ioc δ (1-δ)) :=
    continuous_const.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hh := setIntegral_mono_on (hg.const_mul 2) (hD.add (hw.div_const k)) measurableSet_Ioc
    (fun p hp => residual_point (hd.trans hp.1) (by linarith [hp.2]) hk ht hc xs h (hv p hp) small)
  rw [integral_const_mul,integral_add' hD (hw.div_const k),integral_div,
    setIntegral_const,Real.volume_real_Ioc_of_le (by linarith : δ ≤ 1-δ),smul_eq_mul] at hh
  change err = windowAvg δ g at signed
  change windowAvg δ w / k ≤ err at dom
  change err ≤ D
  unfold windowAvg at dom signed
  rw [div_right_comm,div_le_iff₀ h0] at dom
  rw [eq_div_iff h0.ne'] at signed
  apply le_of_mul_le_mul_right _ h0
  linarith


def forwardTest (p t : ℝ) (xs : List ℝ) (h : ℕ → ℝ) :=
  (p-1/2)*((tilted p t xs h-bern p xs.length h)/t)

theorem unsigned_cancel (δ z t : ℝ) (xs : List ℝ) (h : ℕ → ℝ)
    (hd : δ < 1/2) (hz : xs.sum = z*xs.length) :
    z*(windowAvg δ (fun p => bern p xs.length h) -
       (bern δ xs.length h + bern (1-δ) xs.length h)/2)
    - windowAvg δ (fun p => forwardTest p t xs h) =
    windowAvg δ (fun p => countRemainder p t xs h) := by
  let A := fun p => (p-1/2)*slope0 p xs h
  let B := fun p => countRemainder p t xs h
  have ha : Continuous A := by
    unfold A slope0
    simp only [(tilt_derivative _ xs h).deriv]
    unfold deltaH
    exact (continuous_id'.sub continuous_const).mul
      (continuous_const.mul ((bern_continuous _ _).sub (bern_continuous _ _)))
  have ia : IntegrableOn A (Set.Ioc δ (1-δ)) :=
    ha.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have ib : IntegrableOn B (Set.Ioc δ (1-δ)) :=
    (remainder_cont _ _ _).integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have f : (fun p => forwardTest p t xs h) = A-B := by
    funext p
    simp only [Pi.sub_apply,A,B,countRemainder,forwardTest]
    ring
  have identity := count_identity xs h δ z hd hz
  simp only [intervalIntegral.integral_of_le (by linarith : δ ≤ 1-δ)] at identity
  unfold windowAvg
  rw [← identity,f,integral_sub' ia ib]
  change (∫ p in Set.Ioc δ (1-δ), A p)/(1-2*δ) -
    ((∫ p in Set.Ioc δ (1-δ), A p)-(∫ p in Set.Ioc δ (1-δ), B p))/(1-2*δ) =
    (∫ p in Set.Ioc δ (1-δ), B p)/(1-2*δ)
  ring

/-- A finite count law in a window. The mixed moment identity is checked
    against arbitrary count tables, prior to choosing a conditional mean. -/
structure CountSlice (k δ t C b : ℝ) where
  xs : List ℝ
  z : ℝ
  hz : xs.sum = z*xs.length
  hv : ∀ p ∈ Set.Ioc δ (1-δ), ∀ a ∈ xs, variance p a ≤ C
  π : ℕ → ℝ
  Δ : ℕ → ℝ
  hp : ∀ i ∈ range (xs.length+1), 0 ≤ π i
  mass : ∑ i ∈ range (xs.length+1), π i = 1
  bound : ∀ i ∈ range (xs.length+1), |Δ i| ≤ b/t * π i
  mix : ∀ h : ℕ → ℝ, windowAvg δ (fun p => bern p xs.length (fun i => (h i)^2))/k ≤
    ∑ i ∈ range (xs.length+1), π i*(h i)^2
  moment : ∀ h : ℕ → ℝ, (∑ i ∈ range (xs.length+1), Δ i*h i) =
    z*(windowAvg δ (fun p => bern p xs.length h) -
      (bern δ xs.length h+bern (1-δ) xs.length h)/2)
      - windowAvg δ (fun p => forwardTest p t xs h)

variable {k δ t C b : ℝ}

def residualMass (a : CountSlice k δ t C b) :=
  ∑ i ∈ range (a.xs.length+1), a.π i*(a.Δ i/a.π i)^2

theorem mass_small (a : CountSlice k δ t C b) (hk : 0 < k)
    (hd : 0 < δ) (hd' : δ < 1/2) (ht : 0 < t) (hc : 0 ≤ C)
    (small : 2*(a.xs.length:ℝ)*(C*t^2) ≤ 1) :
    residualMass a ≤ k*((a.xs.length:ℝ)^2*C^2*t^2) := by
  let h := fun i => a.Δ i/a.π i
  refine fine_projection hd hd' hk ht hc a.xs h a.hv small ?_ (a.mix h)
  rw [← unsigned_cancel δ a.z t a.xs h hd' a.hz,← a.moment]
  unfold residualMass h
  apply sum_congr rfl
  intro i _
  by_cases hz : a.π i = 0
  · simp [hz]
  field_simp

theorem mass_coarse (a : CountSlice k δ t C b) :
    residualMass a ≤ b^2 / t^2 := by
  unfold residualMass
  calc
    _ ≤ ∑ i ∈ range (a.xs.length+1), a.π i*(b/t)^2 := by
      apply sum_le_sum
      intro i hi
      rcases (a.hp i hi).eq_or_lt with h|h
      · simp [← h]
      have h1 : |a.Δ i/a.π i| ≤ b/t := by
        rw [abs_div,abs_of_pos h,div_le_iff₀ h]
        exact a.bound i hi
      have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
      rw [sq_abs] at h2
      exact mul_le_mul_of_nonneg_left h2 h.le
    _ = _ := by rw [← sum_mul,a.mass,one_mul,div_pow]

def stepConstant (k C b : ℝ) := max (k*C^2) (max (4*b^2*C^2) (b^2))

theorem mass_min (a : CountSlice k δ t C b) (hk : 0 < k)
    (hd : 0 < δ) (hd' : δ < 1/2) (ht : 0 < t) (hc : 0 ≤ C) :
    residualMass a ≤ stepConstant k C b *
      min ((a.xs.length:ℝ)^2*t^2) (1/t^2) := by
  have h0 : 0 ≤ stepConstant k C b := by unfold stepConstant; positivity
  rw [mul_min_of_nonneg _ _ h0]
  apply le_min
  · rcases le_total (2*(a.xs.length:ℝ)*(C*t^2)) 1 with h|h
    · refine (mass_small a hk hd hd' ht hc h).trans ?_
      exact (le_of_eq (by ring : k*((a.xs.length:ℝ)^2*C^2*t^2) =
        k*C^2*((a.xs.length:ℝ)^2*t^2))).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
    · have hu := mul_le_mul_of_nonneg_left (join_cutoff ht h) (sq_nonneg b)
      have h2 : 4*b^2*C^2 ≤ stepConstant k C b :=
        (le_max_left _ _).trans (le_max_right _ _)
      apply (mass_coarse a).trans
      have h3 := mul_le_mul_of_nonneg_right h2
        (show 0 ≤ (a.xs.length:ℝ)^2*t^2 by positivity)
      rw [← mul_one_div]
      linarith
  · apply (mass_coarse a).trans
    rw [← mul_one_div]
    exact mul_le_mul_of_nonneg_right ((le_max_right _ _).trans (le_max_right _ _)) (by positivity)

end Dropout

#print axioms Dropout.slope_cons
#print axioms Dropout.trial_pair
#print axioms Dropout.dual_trial
#print axioms Dropout.score_young
#print axioms Dropout.trial_scale
#print axioms Dropout.residual_point
#print axioms Dropout.remainder_cont
#print axioms Dropout.fine_projection
#print axioms Dropout.unsigned_cancel
#print axioms Dropout.mass_small
#print axioms Dropout.mass_coarse
#print axioms Dropout.mass_min
