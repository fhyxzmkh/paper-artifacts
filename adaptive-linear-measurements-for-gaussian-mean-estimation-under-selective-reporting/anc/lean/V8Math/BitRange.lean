import V8Math.Median

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

variable {lo hi : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P] {g v : ℝ → ℝ} {b : ℝ}

def deviation (P : Measure ℝ) (g : ℝ → ℝ) :=
  sInf (range (fun c : ℝ => ∫ x, |g x-c| ∂P))

private theorem bounded_int (P : Measure ℝ) [IsProbabilityMeasure P]
    (mg : Measurable g) (hg : ∀ x, g x ∈ Icc lo hi) : Integrable g P :=
  Integrable.of_bound mg.aestronglyMeasurable (max (-lo) hi) (ae_of_all _ fun x => by
    rw [Real.norm_eq_abs,abs_le]
    exact ⟨by linarith [(hg x).1,le_max_left (-lo) hi],(hg x).2.trans (le_max_right _ _)⟩)

private theorem centered_prod (ig : Integrable g P) (mv : Measurable v)
    (hv : ∀ᵐ x ∂P, |v x| ≤ b) (ev : (∫ x, v x ∂P) = 0) (c : ℝ) :
    (∫ x, v x * g x ∂P) = ∫ x, v x * (g x-c) ∂P := by
  have hh : ∀ᵐ x ∂P, ‖v x‖ ≤ b := by simpa only [Real.norm_eq_abs] using hv
  have iv := Integrable.of_bound mv.aestronglyMeasurable b hh
  simp_rw [mul_sub]
  rw [integral_sub (ig.bdd_mul mv.aestronglyMeasurable hh) (iv.mul_const _),
    integral_mul_const,ev,zero_mul,sub_zero]

private theorem abs_prod (ig : Integrable g P) (mv : Measurable v)
    (hv : ∀ᵐ x ∂P, |v x| ≤ b) (ev : (∫ x, v x ∂P) = 0) (c : ℝ) :
    |∫ x, v x * g x ∂P| ≤ b * ∫ x, |g x-c| ∂P := by
  rw [centered_prod ig mv hv ev c,← integral_const_mul]
  apply abs_integral_le_integral_abs.trans
  have hh : ∀ᵐ x ∂P, ‖v x‖ ≤ b := by simpa only [Real.norm_eq_abs] using hv
  have ic : Integrable (fun x => g x - c) P := ig.sub (integrable_const _)
  apply integral_mono_ae (ic.bdd_mul mv.aestronglyMeasurable hh).abs (ic.abs.const_mul b)
  filter_upwards [hv] with x hx
  rw [abs_mul]; exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

/-- The infimum is attained, and the same sign function attains its dual. -/
theorem deviation_dual (P : Measure ℝ) [IsProbabilityMeasure P]
    (mg : Measurable g) (hg : ∀ x, g x ∈ Icc lo hi) :
    ∃ (m : ℝ) (u : ℝ → ℝ), Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      (∫ x, u x ∂P) = 0 ∧ (∫ x, u x * g x ∂P) = deviation P g ∧
      deviation P g = ∫ x, |g x-m| ∂P := by
  obtain ⟨m,u,mu,hu,eu,hs⟩ := median_dual P mg hg
  have ig := bounded_int P mg hg
  have bu := ae_of_all P hu
  have e : (∫ x, u x * g x ∂P) = ∫ x, |g x-m| ∂P := by
    rw [centered_prod ig mu bu eu m]
    simp_rw [hs]
  have d : deviation P g = ∫ x, |g x-m| ∂P := by
    apply le_antisymm
    · apply csInf_le _ (mem_range_self m)
      refine ⟨0,?_⟩
      rintro _ ⟨c,rfl⟩
      exact integral_nonneg fun _ => abs_nonneg _
    · apply le_csInf (range_nonempty _)
      rintro _ ⟨c,rfl⟩
      have hc := abs_prod ig mu bu eu c
      rw [one_mul] at hc
      rw [← e]
      exact (le_abs_self _).trans hc
  exact ⟨m,u,mu,hu,eu,e.trans d.symm,d⟩

omit [IsProbabilityMeasure P] in
private theorem weight_integral {w : ℝ → ℝ}
    (mw : Measurable w) (hw : ∀ᵐ x ∂P, 0 ≤ w x) (f : ℝ → ℝ) :
    (∫ x, f x ∂P.withDensity (fun y => ENNReal.ofReal (w y))) =
      ∫ x, w x * f x ∂P := by
  rw [integral_withDensity_eq_integral_toReal_smul mw.ennreal_ofReal
    (ae_of_all _ (fun _ => ENNReal.ofReal_lt_top))]
  apply integral_congr_ae
  filter_upwards [hw] with x hx
  rw [ENNReal.toReal_ofReal hx,smul_eq_mul]

omit [IsProbabilityMeasure P] in
private theorem weighted_center (ig : Integrable g P)
    (mv : Measurable v) (hv : ∀ᵐ x ∂P, |v x| ≤ b) (hb : b ≤ 1) :
    (∫ x, g x ∂P.withDensity (fun y => ENNReal.ofReal (1+v y))) =
      (∫ x, g x ∂P) + ∫ x, v x * g x ∂P := by
  have nn : ∀ᵐ x ∂P, 0 ≤ 1+v x := by
    filter_upwards [hv] with x hx
    linarith [(abs_le.mp hx).1]
  have hh : ∀ᵐ x ∂P, ‖v x‖ ≤ b := by simpa only [Real.norm_eq_abs] using hv
  rw [weight_integral (w:=fun x => 1+v x) (measurable_const.add mv) nn]
  simp_rw [add_mul,one_mul]
  exact integral_add ig (ig.bdd_mul mv.aestronglyMeasurable hh)

def bitRange (μ ε : ℝ) (g : ℝ → ℝ) : Set ℝ :=
  {z | ∃ p : Measure ℝ, InBand μ ε p ∧ z = ∫ x, g x ∂p}

private theorem bit_upper {μ ε : ℝ} (he : ε ≤ 1/2)
    (mg : Measurable g) (hg : ∀ x, g x ∈ Icc lo hi)
    {z : ℝ} (hz : z ∈ bitRange μ ε g) :
    |z - ∫ x, g x ∂gaussianReal μ 1| ≤ ε * deviation (gaussianReal μ 1) g := by
  let G := gaussianReal μ 1
  obtain ⟨p,⟨ip,w,mw,hw,hp⟩,rfl⟩ := hz
  let v (x : ℝ) := w x - 1
  have mv : Measurable v := mw.sub measurable_const
  have hv : ∀ᵐ x ∂G, |v x| ≤ ε := by
    filter_upwards [hw] with x hx
    unfold v
    rw [abs_le]
    constructor <;> linarith [hx.1,hx.2]
  have eq : p = G.withDensity (fun y => ENNReal.ofReal (1+v y)) := by
    simpa [v,G] using hp
  have shift {f : ℝ → ℝ} (hf : Integrable f G) :
      (∫ x, f x ∂p) = (∫ x, f x ∂G) + ∫ x, v x * f x ∂G := by
    rw [eq]; exact weighted_center hf mv hv (by linarith)
  have ev : (∫ x, v x ∂G) = 0 := by
    have h := shift (integrable_const (1:ℝ))
    simpa using h.symm
  obtain ⟨m,_,_,_,_,_,d⟩ := deviation_dual G mg hg
  have ig := bounded_int G mg hg
  change |(∫ x, g x ∂p) - ∫ x, g x ∂G| ≤ ε * deviation G g
  rw [shift ig,add_sub_cancel_left,d]
  exact abs_prod ig mv hv ev m

private theorem scale_choice {d a ε : ℝ} (he : 0 ≤ ε) (hd : 0 ≤ d) (ha : |a| ≤ ε*d) :
    ∃ r : ℝ, |r| ≤ ε ∧ r*d = a := by
  rcases hd.eq_or_lt with h|h
  · rw [← h,mul_zero] at ha
    exact ⟨0,by simpa using he,by rw [zero_mul,(abs_nonpos_iff.mp ha)]⟩
  exact ⟨a/d,by rwa [abs_div,abs_of_pos h,div_le_iff₀ h],div_mul_cancel₀ a h.ne'⟩

private theorem bit_attain {μ ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2))
    (mg : Measurable g) (hg : ∀ x, g x ∈ Icc lo hi)
    {z : ℝ} (hz : |z - ∫ x, g x ∂gaussianReal μ 1| ≤ ε * deviation (gaussianReal μ 1) g) :
    z ∈ bitRange μ ε g := by
  let G := gaussianReal μ 1
  obtain ⟨m,u,mu,hu,eu,ed,dm⟩ := deviation_dual G mg hg
  have hd : 0 ≤ deviation G g := by rw [dm]; exact integral_nonneg (fun _ => abs_nonneg _)
  obtain ⟨r,hr,eq⟩ := scale_choice he.1 hd hz
  let v (x : ℝ) := r*u x
  have mv : Measurable v := measurable_const.mul mu
  have hv : ∀ x, |v x| ≤ ε := by
    intro x
    unfold v; rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (hu x)).trans hr
  have hw : ∀ x, 1+v x ∈ Icc (1-ε) (1+ε) := by
    intro x
    obtain ⟨a,b⟩ := abs_le.mp (hv x)
    exact ⟨by linarith,by linarith⟩
  let p := G.withDensity (fun y => ENNReal.ofReal (1+v y))
  have ip : IsProbabilityMeasure p := by
    have nn : 0 ≤ᵐ[G] (fun x => 1+v x) :=
      ae_of_all G fun x => (show 0 ≤ 1-ε by linarith [he.2]).trans (hw x).1
    have iu := Integrable.of_bound (μ:=G) mu.aestronglyMeasurable 1
      (ae_of_all _ fun x => by rw [Real.norm_eq_abs]; exact hu x)
    have iv : Integrable v G := iu.const_mul r
    have iw : Integrable (fun x => 1+v x) G := (integrable_const _).add iv
    constructor
    unfold p
    rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
      ← ofReal_integral_eq_lintegral_ofReal iw nn,integral_add (integrable_const _) iv]
    unfold v
    rw [integral_const_mul,eu]
    simp
  refine ⟨p,⟨ip,fun x => 1+v x,measurable_const.add mv,ae_of_all _ hw,rfl⟩,?_⟩
  unfold p
  rw [weighted_center (bounded_int G mg hg) mv (ae_of_all _ hv) (by linarith [he.2])]
  unfold v
  simp_rw [mul_assoc]
  rw [integral_const_mul,ed,eq]
  unfold G; ring

/-- (range) in binary.tex. In particular one must adjust the sign on level sets
    of positive measure. No density assumption on the encoder output is needed. -/
theorem bit_range (μ : ℝ) {ε : ℝ} (he : ε ∈ Icc (0:ℝ) (1/2))
    (mg : Measurable g) (hg : ∀ x, g x ∈ Icc lo hi) :
    bitRange μ ε g =
      Icc ((∫ x, g x ∂gaussianReal μ 1) - ε*deviation (gaussianReal μ 1) g)
          ((∫ x, g x ∂gaussianReal μ 1) + ε*deviation (gaussianReal μ 1) g) := by
  ext z
  constructor
  · intro hz
    obtain ⟨a,b⟩ := abs_le.mp (bit_upper he.2 mg hg hz)
    exact ⟨by linarith,by linarith⟩
  · rintro ⟨a,b⟩
    apply bit_attain he mg hg
    rw [abs_le]
    constructor <;> linarith

end
end V8.RealModel
