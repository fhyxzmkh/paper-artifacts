import AveragedCounts
import AdjacentCounts
open MeasureTheory Finset
noncomputable section
namespace Dropout
set_option maxHeartbeats 1900000

/-- One ordinary window. The same statistics are valid for either
    choice of the sparse flag. K is a uniform upper bound on k. -/
structure Ordinary (K : ℝ) where
  k : ℕ
  hk : 4 ≤ (k:ℝ)
  hK : (k:ℝ) ≤ K
  xs : List ℝ
  dir : ∀ z ∈ xs, |z| ≤ 1/2
  z : ℝ
  mean : xs.sum = z*xs.length
  hz : |z| ≤ 1/2
  cells : CellCounts k xs.length
  sparse : Bool

variable {K : ℝ} (a : Ordinary K)
def margin := 1/(a.k:ℝ)
def ValidStep (t : ℝ) := 0 < t ∧ t ≤ margin a

theorem margin_bounds : 0 < margin a ∧ margin a ≤ 1/4 := by
  have h := a.hk
  have hk : 0 < (a.k:ℝ) := by linarith
  exact ⟨by unfold margin; positivity,one_div_le_one_div_of_le (by norm_num) h⟩

theorem trial_valid {t p : ℝ} (ht : ValidStep a t)
    (hp : p ∈ Set.Ioc (margin a) (1-margin a)) :
    ∀ z ∈ a.xs, p-t*z ∈ Set.Icc (0:ℝ) 1 := by
  intro z hz
  have h := abs_le.mp (a.dir z hz)
  constructor <;> nlinarith [ht.1,ht.2,hp.1,hp.2,h.1,h.2]

theorem variance_limit (p : ℝ) (hp : p ∈ Set.Ioc (margin a) (1-margin a)) :
    ∀ z ∈ a.xs, variance p z ≤ K^2 := by
  intro z hz
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  have hl := (margin_bounds a).1
  have hp' := hp.1
  have hq : margin a ≤ 1-p := by linarith [hp.2]
  have hd : 0 < p*(1-p) := mul_pos (hl.trans hp') (hl.trans_le hq)
  have hm := mul_le_mul hp'.le hq hl.le (hl.trans hp').le
  have he : (a.k:ℝ)^2*(margin a*margin a) = 1 := by unfold margin; field_simp
  have hz' := abs_le.mp (a.dir z hz)
  unfold variance
  rw [div_le_iff₀ hd]
  calc
    z^2 ≤ 1 := by nlinarith [hz'.1,hz'.2]
    _ = (a.k:ℝ)^2*(margin a*margin a) := he.symm
    _ ≤ _ := mul_le_mul (by nlinarith [a.hK]) hm (by positivity) (sq_nonneg K)

def tiltJoint (t : ℝ) (r : ℕ) :=
  (tiltedAt (margin a) t a.xs r + gammaAt (margin a) a.xs.length r)/(2*a.k)

def tiltSigned (t : ℝ) (r : ℕ) :=
  windowAvg (margin a) (fun p =>
    ((- (a.k:ℝ) * (2*(p-1/2)/t)) * tilted p t a.xs (hit r) +
      (- (a.k:ℝ) * (-2*(p-1/2)/t)) * bern p a.xs.length (hit r))/(2*a.k))

theorem signed_difference (t : ℝ) (r : ℕ) :
    tiltSigned a t r = -forwardAt (margin a) t a.xs r := by
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  unfold tiltSigned forwardAt windowAvg
  rw [← neg_div,← integral_neg]
  congr 1
  apply integral_congr_ae
  filter_upwards with p
  unfold forwardTest
  field_simp
  ring

theorem tilted_nonneg {t : ℝ} (ht : ValidStep a t) (r : ℕ) :
    0 ≤ tiltedAt (margin a) t a.xs r := by
  have h := (margin_bounds a).2
  apply div_nonneg _ (by linarith : 0 ≤ 1-2*margin a)
  apply setIntegral_nonneg measurableSet_Ioc
  intro p hp
  exact tilt_nonneg p t a.xs (trial_valid a ht hp) (hit r)
    (fun i => by unfold hit; split <;> norm_num)

theorem forward_bound {t : ℝ} (ht : ValidStep a t) (r : ℕ) :
    |forwardAt (margin a) t a.xs r| ≤ (a.k:ℝ)/t * tiltJoint a t r := by
  have hk : 0 < (a.k:ℝ) := by linarith [a.hk]
  have ht' := ht.1
  have hl := (margin_bounds a).1
  have hw : 0 < 1-2*margin a := by linarith [(margin_bounds a).2]
  let S := Set.Ioc (margin a) (1-margin a)
  let u := fun p => tilted p t a.xs (hit r)
  let g := fun p => bern p a.xs.length (hit r)
  let f := fun p => forwardTest p t a.xs (hit r)
  have hi : IntegrableOn f S := (forward_continuous _ _ _).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self
  have iu : IntegrableOn u S := (tilt_continuous _ _ _).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self
  have ig : IntegrableOn g S := (bern_continuous _ _).integrableOn_Icc.mono_set
    Set.Ioc_subset_Icc_self
  have hg : IntegrableOn (fun p => (u p + g p)/(2*t)) S := (iu.add ig).div_const _
  have hh : |∫ p in S, f p| ≤ ∫ p in S, (u p+g p)/(2*t) := by
    apply (abs_integral_le_integral_abs).trans
    apply setIntegral_mono_on hi.abs hg measurableSet_Ioc
    intro p hp
    have hu : 0 ≤ u p := tilt_nonneg p t a.xs (trial_valid a ht hp) _
      (fun i => by unfold hit; split <;> norm_num)
    have hb : 0 ≤ g p := bern_atom_nonneg p ⟨by linarith [hp.1],by linarith [hp.2]⟩ _ _
    have hm : |p-1/2| ≤ 1/2 := abs_le.mpr ⟨by linarith [hp.1],by linarith [hp.2]⟩
    change |(p-1/2)*((u p-g p)/t)| ≤ _
    rw [abs_mul,abs_div,abs_of_pos ht']
    have hd : |u p-g p| ≤ u p+g p := abs_le.mpr ⟨by linarith,by linarith⟩
    refine (mul_le_mul hm (div_le_div_of_nonneg_right hd ht'.le) (by positivity)
      (by norm_num)).trans ?_
    exact le_of_eq (by field_simp)
  rw [integral_div,integral_add iu ig] at hh
  unfold forwardAt tiltJoint tiltedAt gammaAt windowAvg
  rw [abs_div,abs_of_pos hw]
  refine (div_le_div_of_nonneg_right hh hw.le).trans ?_
  exact le_of_eq (by unfold S u g; field_simp)

end Dropout

#print axioms Dropout.margin_bounds
#print axioms Dropout.trial_valid
#print axioms Dropout.variance_limit
#print axioms Dropout.signed_difference
#print axioms Dropout.tilted_nonneg
#print axioms Dropout.forward_bound
