import V8Math.ReverseRisk

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open InformationTheory
variable {Ω : Type} [MeasurableSpace Ω] {G P Q : Measure Ω} {f g : Ω → ℝ}

theorem harmonic_gap (hf : PositiveDensity G f) (hg : PositiveDensity G g) (x : Ω) :
    signedHalf f g x^2/arithmeticDensity f g x = arithmeticDensity f g x-harmonicDensity f g x := by
  have hh := add_pos (hf.pos x) (hg.pos x)
  unfold signedHalf harmonicDensity arithmeticDensity
  field_simp
  ring

theorem harmonic_variation (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    (∫ x, |signedHalf f g x| ∂G)^2 ≤ 1-harmonicMass G f g := by
  have ha := arithmetic_density hf hg
  have hi : Integrable (signedHalf f g) G := (hf.int.sub hg.int).div_const 2
  let c := ∫ x, |signedHalf f g x| ∂G
  have hj : Integrable (fun x => arithmeticDensity f g x-harmonicDensity f g x) G :=
    ha.int.sub (harmonic_int hf hg)
  have hu : Integrable (fun x => arithmeticDensity f g x-harmonicDensity f g x -
      2*c*|signedHalf f g x|) G := hj.sub (hi.abs.const_mul _)
  have h : 0 ≤ ∫ x, arithmeticDensity f g x-harmonicDensity f g x -
      2*c*|signedHalf f g x| + c^2*arithmeticDensity f g x ∂G := by
    apply integral_nonneg
    intro x
    simp only [Pi.zero_apply]
    rw [← harmonic_gap hf hg]
    have ht := ha.pos x
    field_simp
    linarith [sq_abs (signedHalf f g x),sq_nonneg (|signedHalf f g x| - c*arithmeticDensity f g x)]
  rw [integral_add hu (ha.int.const_mul _),integral_sub hj (hi.abs.const_mul _),
    integral_sub ha.int (harmonic_int hf hg),integral_const_mul,integral_const_mul,ha.one] at h
  unfold harmonicMass
  unfold c at h
  linarith

theorem harmonic_overlap (hf : PositiveDensity G f) (hg : PositiveDensity G g) :
    CommonMass (byDensity G f) (byDensity G g) (1-√(1-harmonicMass G f g)) := by
  let m (x : Ω) := min (f x) (g x)
  have hn (x : Ω) : 0 ≤ m x := le_min (hf.pos x).le (hg.pos x).le
  have he (x : Ω) : m x = arithmeticDensity f g x - |signedHalf f g x| := by
    unfold m arithmeticDensity signedHalf
    rcases le_total (f x) (g x) with h|h
    · rw [min_eq_left h,abs_of_nonpos (by linarith : (f x-g x)/2 ≤ 0)]
      ring
    · rw [min_eq_right h,abs_of_nonneg (by linarith : 0 ≤ (f x-g x)/2)]
      ring
  have ha := arithmetic_density hf hg
  have hi : Integrable (signedHalf f g) G := (hf.int.sub hg.int).div_const 2
  have hm : Integrable m G := by
    rw [funext he]
    exact ha.int.sub hi.abs
  refine ⟨byDensity G m,withDensity_mono (ae_of_all _ fun _ => ENNReal.ofReal_le_ofReal
    (min_le_left _ _)),withDensity_mono (ae_of_all _ fun _ => ENNReal.ofReal_le_ofReal
      (min_le_right _ _)),?_⟩
  rw [byDensity,Measure.real_def,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hm (ae_of_all _ hn),
    ENNReal.toReal_ofReal (integral_nonneg hn)]
  simp_rw [he]
  rw [integral_sub ha.int hi.abs,ha.one]
  exact sub_le_sub le_rfl (le_sqrt_of_sq_le (harmonic_variation hf hg))

theorem reverse_overlap [IsProbabilityMeasure G] [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (ha : P ≪ G) (hb : Q ≪ G) (hp : klDiv G P ≠ ⊤) (hq : klDiv G Q ≠ ⊤) :
    CommonMass P Q (1-√((klDiv G P).toReal+(klDiv G Q).toReal)) := by
  obtain ⟨hf,he⟩ := positiveDensity_of_reverse ha hp
  obtain ⟨hg,hk⟩ := positiveDensity_of_reverse hb hq
  have hz := harmonic_mass_lower hf hg
  have hh := harmonic_overlap hf hg
  rw [he,hk] at hz hh
  exact hh.relax (sub_le_sub le_rfl (sqrt_le_sqrt (by linarith)))

end
end V8.RealModel
