import V8Math.WorstOpeningVariation
import V8Math.WorstOpeningEnvelope
import V8Math.FullCDF
import V8Math.TravelBand

open Real Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 950000

namespace V8.RealModel.WorstOpening
noncomputable section

private theorem cdf_interval_oc {p : Measure ℝ} [IsProbabilityMeasure p] {a b : ℝ}
    (h : a ≤ b) : p.real (Ioc a b) = cdf p b-cdf p a := by
  have he : Iic b \ Iic a = Ioc a b := by
    ext x
    simp [and_comm]
  rw [← he, measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic, cdf_eq_real, cdf_eq_real]

private theorem cdf_interval_cc {p : Measure ℝ} [IsProbabilityMeasure p] {a b : ℝ}
    (h : a ≤ b) (ha : p {a} = 0) : p.real (Icc a b) = cdf p b-cdf p a := by
  have he : Icc a b \ {a} = Ioc a b := by
    ext x
    simp only [Set.mem_sdiff, mem_Icc, mem_singleton_iff, mem_Ioc]
    constructor
    · rintro ⟨⟨hl, hr⟩, hn⟩
      exact ⟨lt_of_le_of_ne hl (Ne.symm hn),hr⟩
    · rintro ⟨hl,hr⟩
      exact ⟨⟨hl.le,hr⟩,hl.ne'⟩
  have hs : ({a} : Set ℝ) ⊆ Icc a b := singleton_subset_iff.mpr ⟨le_rfl,h⟩
  have hh := cdf_interval_oc (p:=p) h
  rw [← he, measureReal_sdiff hs (measurableSet_singleton a), Measure.real_def p {a}, ha,
    ENNReal.toReal_zero, sub_zero] at hh
  exact hh

private theorem band_singleton_null {p : Measure ℝ} (hp : InBand 0 (1/2) p)
    (x : ℝ) : p {x} = 0 :=
  (hp.ac_standard.trans (gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero)) (by simp)

theorem band_window_cdf {p : Measure ℝ} {c : ℝ} (hp : InBand 0 (1/2) p)
    (hc : 0 ≤ c) (x : ℝ) : window c p x = cdf p (x+c)-cdf p (x-c) := by
  let _ := hp.1
  exact cdf_interval_cc (by linarith) (band_singleton_null hp _)

theorem band_window_continuous {p : Measure ℝ} {c : ℝ} (hp : InBand 0 (1/2) p)
    (hc : 0 ≤ c) : Continuous (window c p) := by
  have hF := (hp.full (by norm_num)).cont
  have he : window c p = (fun x ↦ cdf p (x+c)-cdf p (x-c)) :=
    funext (band_window_cdf hp hc)
  rw [he]
  exact (hF.comp (continuous_id.add continuous_const)).sub (hF.comp (continuous_id.sub continuous_const))

def normalCDF (x : ℝ) : ℝ := 1-Q x

theorem normalCDF_eq (x : ℝ) : cdf G x = normalCDF x := by
  rw [cdf_eq_real, gaussian_left_tail, sub_zero, standardG_tail_symmetry]
  rfl

theorem dNormalCDF (x : ℝ) : HasDerivAt normalCDF (phi x) x := by
  convert (dQ x).const_sub (1:ℝ) using 1
  all_goals first | rfl | ring

theorem gaussian_interval {a b : ℝ} (hab : a ≤ b) :
    G.real (Icc a b) = normalCDF b - normalCDF a := by
  rw [cdf_interval_cc hab (band_singleton_null (gaussian_in_band 0 (by norm_num)) _),
    normalCDF_eq, normalCDF_eq]

theorem gaussian_interval_oc {a b : ℝ} (hab : a ≤ b) :
    G.real (Ioc a b) = normalCDF b - normalCDF a := by
  rw [cdf_interval_oc hab, normalCDF_eq, normalCDF_eq]

theorem normalCDF_reflection (x : ℝ) : normalCDF (-x) = 1-normalCDF x := by
  unfold normalCDF
  rw [standardG_tail_symmetry]

theorem gaussian_window_formula {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    window c G x = 1-Q (c-x)-Q (c+x) := by
  rw [band_window_cdf (gaussian_in_band 0 (by norm_num)) hc, normalCDF_eq, normalCDF_eq]
  unfold normalCDF
  rw [show x-c = -(c-x) by ring, standardG_tail_symmetry, add_comm c x]
  ring

theorem gaussian_window_even {c : ℝ} (hc : 0 ≤ c) (x : ℝ) :
    window c G (-x) = window c G x := by
  rw [gaussian_window_formula hc, gaussian_window_formula hc]
  rw [sub_neg_eq_add,show c+ -x = c-x from (sub_eq_add_neg c x).symm]
  ring

theorem gaussian_window_strictAnti {c : ℝ} (hc : 0 < c) :
    StrictAntiOn (window c G) (Ici 0) := by
  have hd (x : ℝ) : HasDerivAt (window c G) (phi (x+c)-phi (x-c)) x := by
    have he : window c G = (fun y ↦ normalCDF (y+c)-normalCDF (y-c)) :=
      funext fun y ↦ gaussian_interval (by linarith)
    rw [he]
    have hL := (dNormalCDF (x+c)).comp x ((hasDerivAt_id' x).add_const c)
    have hR := (dNormalCDF (x-c)).comp x ((hasDerivAt_id' x).sub_const c)
    convert hL.sub hR using 1
    all_goals first | rfl | ring
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
  · intro x _
    exact (hd x).hasDerivWithinAt
  intro x hx
  have hx' : 0 < x := by simpa only [interior_Ici,mem_Ioi] using hx
  apply sub_neg.mpr
  rw [phi_eq,phi_eq]
  apply mul_lt_mul_of_pos_left (exp_lt_exp.mpr _) (by positivity)
  nlinarith only [mul_pos hx' hc]

private theorem gaussian_ray_pair {c x y : ℝ} (hc : 1.35 ≤ c) (hx : radius ≤ x) (hxy : x < y) :
    3*(normalCDF (y+c)-normalCDF (x+c)) < normalCDF (y-c)-normalCDF (x-c) := by
  let F (s : ℝ) := normalCDF (s-c)-3*normalCDF (s+c)
  have hd (s : ℝ) : HasDerivAt F (phi (s-c)-3*phi (s+c)) s := by
    have hl := (dNormalCDF (s-c)).comp s ((hasDerivAt_id' s).sub_const c)
    have hr := (dNormalCDF (s+c)).comp s ((hasDerivAt_id' s).add_const c)
    convert hl.sub (hr.const_mul 3) using 1
    all_goals first | rfl | ring
  obtain ⟨u,hu,he⟩ := exists_hasDerivAt_eq_slope F (fun s ↦ phi (s-c)-3*phi (s+c)) hxy
    (fun s _ ↦ (hd s).continuousAt.continuousWithinAt) (fun s _ ↦ hd s)
  have hp : 0 < phi (u-c)-3*phi (u+c) := sub_pos.mpr (phi_shift_at_radius hc (hx.trans hu.1.le))
  rw [he] at hp
  have hh := (lt_div_iff₀ (sub_pos.mpr hxy)).mp hp
  unfold F at hh
  linarith only [hh]

theorem band_window_right_ray {p : Measure ℝ} {c : ℝ} (hp : InBand 0 (1/2) p)
    (hc : 1.35 ≤ c) : StrictAntiOn (window c p) (Ici radius) := by
  let _ := hp.1
  intro x hx y hy hxy
  have hr := (band_event (le_refl (1/2:ℝ)) hp (measurableSet_Ioc (a:=x+c) (b:=y+c))).2
  have hl := (band_event (le_refl (1/2:ℝ)) hp (measurableSet_Ioc (a:=x-c) (b:=y-c))).1
  rw [cdf_interval_oc (p:=p) (by linarith), gaussian_interval_oc (by linarith)] at hr hl
  rw [band_window_cdf hp (by linarith), band_window_cdf hp (by linarith)]
  have hg := gaussian_ray_pair hc hx hxy
  linarith only [hr,hl,hg]

theorem band_window_left_ray {p : Measure ℝ} {c : ℝ} (hp : InBand 0 (1/2) p)
    (hc : 1.35 ≤ c) : StrictMonoOn (window c p) (Iic (-radius)) := by
  let _ := hp.1
  intro x hx y hy hxy
  have hr := (band_event (le_refl (1/2:ℝ)) hp (measurableSet_Ioc (a:=x+c) (b:=y+c))).1
  have hl := (band_event (le_refl (1/2:ℝ)) hp (measurableSet_Ioc (a:=x-c) (b:=y-c))).2
  rw [cdf_interval_oc (p:=p) (by linarith), gaussian_interval_oc (by linarith)] at hr hl
  rw [band_window_cdf hp (by linarith), band_window_cdf hp (by linarith)]
  have hz : radius ≤ -y := by have hh : y≤ -radius := hy; linarith
  have hg := gaussian_ray_pair hc hz (neg_lt_neg hxy)
  have he₁ : -x+c = -(x-c) := by ring
  have he₂ : -y+c = -(y-c) := by ring
  have he₃ : -x-c = -(x+c) := by ring
  have he₄ : -y-c = -(y+c) := by ring
  rw [he₁,he₂,he₃,he₄,normalCDF_reflection,normalCDF_reflection,
    normalCDF_reflection,normalCDF_reflection] at hg
  linarith only [hr,hl,hg]

theorem level_isCompact {p : Measure ℝ} {c m : ℝ} (hp : InBand 0 (1/2) p)
    (hc : 0 ≤ c) (hm : 0 < m) : IsCompact {x | m ≤ window c p x} := by
  have hclosed : IsClosed {x | m ≤ window c p x} :=
    isClosed_le continuous_const (band_window_continuous hp hc)
  have hQ : ∀ᶠ t in atTop, Q t < m/(3/2) :=
    Q_limit.eventually (Iio_mem_nhds (div_pos hm (by norm_num)))
  obtain ⟨a,ha⟩ := eventually_atTop.1 hQ
  let M := max 0 a+c
  apply (isCompact_Icc (a:=-M) (b:=M)).of_isClosed_subset hclosed
  intro x hx
  change m ≤ window c p x at hx
  have hug (x : ℝ) : window c G x ≤ Q (x-c) := by
    rw [gaussian_window_formula hc, show x-c = -(c-x) by ring, standardG_tail_symmetry]
    linarith only [(Q_pos (c+x)).le]
  have hH := (band_event (le_refl (1/2:ℝ)) hp (measurableSet_Icc (a:=x-c) (b:=x+c))).2
  change window c p x ≤ (1+1/2)*window c G x at hH
  have hM (y : ℝ) (hy : M < y) : Q (y-c) < m/(3/2) := by
    apply ha
    have hh : a ≤ max 0 a := le_max_right _ _
    dsimp [M] at hy
    linarith only [hh,hy]
  constructor
  · by_contra! hs
    have h := hM (-x) (by linarith)
    have hlo := hug (-x)
    rw [gaussian_window_even hc] at hlo
    linarith only [h,hlo,hH,hx]
  · by_contra! hs
    have h := hM x hs
    linarith only [h,hug x,hH,hx]

end
end V8.RealModel.WorstOpening
