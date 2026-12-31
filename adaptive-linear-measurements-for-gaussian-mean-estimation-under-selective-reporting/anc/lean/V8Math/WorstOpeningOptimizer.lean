import V8Math.WorstOpeningCore

open Real Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel.WorstOpening
noncomputable section

def extremalRatio (x : ℝ) : ℝ :=
  3/2 - (Icc (-centralRadius) centralRadius).indicator (fun _ ↦ (1:ℝ)) x

theorem extremalRatio_norm : Ratio extremalRatio := by
  refine ⟨measurable_const.sub (measurable_const.indicator measurableSet_Icc), ?_, ?_⟩
  · intro x
    by_cases hx : x ∈ Icc (-centralRadius) centralRadius <;>
      norm_num [extremalRatio,Set.indicator,hx]
  · have hz : 0 ≤ centralRadius := by linarith [centralRadius_bounds.1]
    unfold extremalRatio
    rw [integral_sub (integrable_const _) ((integrable_const _).indicator measurableSet_Icc),
      integral_const,probReal_univ,one_smul]
    change (3/2:ℝ) - (∫ x, (Icc (-centralRadius) centralRadius).indicator (1 : ℝ → ℝ) x ∂G) = 1
    rw [integral_indicator_one measurableSet_Icc,gaussian_centered_interval hz,centralRadius_tail]
    norm_num

private theorem boundary_eq {H : ℝ → ℝ} {m a b : ℝ} (hH : Continuous H)
    (ha : IsLeast {x | m ≤ H x} a) (hb : IsGreatest {x | m ≤ H x} b) :
    H a = m ∧ H b = m := by
  have ho : IsOpen {x | m<H x} := isOpen_lt continuous_const hH
  constructor
  · apply le_antisymm _ ha.1
    by_contra! h
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho a h
    have hmem : a-ε/2 ∈ Metric.ball a ε := by
      rw [Metric.mem_ball,Real.dist_eq,show a-ε/2-a = -ε/2 by ring,abs_of_nonpos (by linarith)]
      linarith
    have hi : m < H (a-ε/2) := he hmem
    have hA : a-ε/2 ∈ {x | m ≤ H x} := show m ≤ H (a-ε/2) from hi.le
    linarith only [hε,ha.2 hA]
  · apply le_antisymm _ hb.1
    by_contra! h
    obtain ⟨ε,hε,he⟩ := Metric.isOpen_iff.mp ho b h
    have hmem : b+ε/2 ∈ Metric.ball b ε := by
      rw [Metric.mem_ball,Real.dist_eq,show b+ε/2-b = ε/2 by ring,abs_of_nonneg (by positivity)]
      linarith
    have hi : m < H (b+ε/2) := he hmem
    have hB : b+ε/2 ∈ {x | m ≤ H x} := show m ≤ H (b+ε/2) from hi.le
    linarith only [hε,hb.2 hB]

private theorem gaussian_endpoint_curve_anti {c : ℝ} (hc : 1.35 ≤ c) :
    StrictAntiOn
      (fun x ↦ (3/2)*normalCDF (x+c)-(1/2)*normalCDF (x-c)-normalCDF x)
      (Ici radius) := by
  have hd (x : ℝ) : HasDerivAt
      (fun x ↦ (3/2)*normalCDF (x+c)-(1/2)*normalCDF (x-c)-normalCDF x)
      ((3/2)*phi (x+c)-(1/2)*phi (x-c)-phi x) x := by
    have hl := (dNormalCDF (x+c)).comp x ((hasDerivAt_id' x).add_const c)
    have hr := (dNormalCDF (x-c)).comp x ((hasDerivAt_id' x).sub_const c)
    convert ((hl.const_mul (3/2)).sub (hr.const_mul (1/2))).sub (dNormalCDF x) using 1
    all_goals first | rfl | ring
  apply strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (fun x _ ↦ (hd x).continuousAt.continuousWithinAt)
    (fun x _ ↦ (hd x).hasDerivWithinAt)
  intro x hx
  have ht : radius ≤ x := interior_subset hx
  linarith only [phi_shift_at_radius hc ht,phi_pos x]

private theorem central_deficit_interval {f : ℝ → ℝ} {a b : ℝ}
    (hf : ∀ᵐ x ∂G, f x = 3/2-(Icc a b).indicator (fun _ ↦ (1:ℝ)) x) :
    deficit f = G.restrict (Icc a b) := by
  rw [deficit,ratioLaw,← withDensity_indicator_one measurableSet_Icc]
  apply withDensity_congr_ae
  filter_upwards [hf] with x hx
  by_cases hm : x ∈ Icc a b <;> norm_num [hx,Set.indicator,hm]

theorem window_endpoint_balance {f : ℝ → ℝ} {c u v : ℝ} (hf : Ratio f)
    (hc : 1.35 ≤ c) (hu : radius ≤ u) (hv : radius ≤ v)
    (hdef : deficit f = G.restrict (Icc (-u) v))
    (he : window c (ratioLaw f) (-u) = window c (ratioLaw f) v) : u = v := by
  have hc' : 0<c := by linarith
  have hu' : 0≤u := (show 0≤radius by norm_num [radius]).trans hu
  have hv' : 0≤v := (show 0≤radius by norm_num [radius]).trans hv
  rw [deficit_window hf,deficit_window hf,hdef,measureReal_restrict_apply measurableSet_Icc,
    measureReal_restrict_apply measurableSet_Icc] at he
  rcases le_or_gt (u+v) c with hsum|hsum
  · have he₁ : Icc (-u-c) (-u+c) ∩ Icc (-u) v = Icc (-u) v := by
      apply inter_eq_right.mpr
      intro x hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    have he₂ : Icc (v-c) (v+c) ∩ Icc (-u) v = Icc (-u) v := by
      apply inter_eq_right.mpr
      intro x hx
      exact ⟨by linarith [hx.1],by linarith [hx.2]⟩
    rw [he₁,he₂,gaussian_window_even hc'.le] at he
    apply (gaussian_window_strictAnti hc').injOn hu' hv'
    linarith only [he]
  · have he₁ : Icc (-u-c) (-u+c) ∩ Icc (-u) v = Icc (-u) (-u+c) := by
      ext x
      simp only [mem_inter_iff,mem_Icc]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨h₂.1,h₁.2⟩
      · rintro ⟨hl,hr⟩
        exact ⟨⟨by linarith,hr⟩,⟨hl,by linarith⟩⟩
    have he₂ : Icc (v-c) (v+c) ∩ Icc (-u) v = Icc (v-c) v := by
      ext x
      simp only [mem_inter_iff,mem_Icc]
      constructor
      · rintro ⟨h₁,h₂⟩
        exact ⟨h₁.1,h₂.2⟩
      · rintro ⟨hl,hr⟩
        exact ⟨⟨hl,by linarith⟩,⟨by linarith,hr⟩⟩
    rw [he₁,he₂,gaussian_window_even hc'.le,band_window_cdf (gaussian_in_band 0 (by norm_num)) hc'.le,
      band_window_cdf (gaussian_in_band 0 (by norm_num)) hc'.le,normalCDF_eq,normalCDF_eq,
      normalCDF_eq,normalCDF_eq,gaussian_interval (by linarith),gaussian_interval (by linarith),
      show -u+c = -(u-c) by ring,normalCDF_reflection,normalCDF_reflection] at he
    apply (gaussian_endpoint_curve_anti hc).injOn hu hv
    linarith only [he]

theorem minimizing_ratio_eq {f : ℝ → ℝ} {c : ℝ} (hf : Ratio f) (hc : 1.35 ≤ c)
    (hmin : IsMinOn (closedCost c) laws hf.toLaw) : f =ᵐ[G] extremalRatio := by
  let H := window c (ratioLaw f)
  have hc' : 0 < c := by linarith
  have hp := mem_laws.mp hf.mem_laws
  obtain ⟨m,hm,hmC⟩ := closedCost_median hc' hf hmin
  have hcore := closedCost_core hf hc hm (hmC.mono fun _ h ↦ h.2)
  let A := {x | m ≤ H x}
  have hA : IsCompact A := level_isCompact hp hc'.le hm
  have h0 : (0:ℝ)∈Icc (-radius) radius := by norm_num [radius]
  have hne : A.Nonempty := ⟨0,(hcore 0 h0).le⟩
  obtain ⟨a,ha⟩ := hA.exists_isLeast hne
  obtain ⟨b,hb⟩ := hA.exists_isGreatest hne
  have hh := boundary_eq (band_window_continuous hp hc'.le) ha hb
  have haD : a≤ -radius := ha.2
    (show -radius∈A from (hcore _ ⟨le_rfl, by norm_num [radius]⟩).le)
  have hbD : radius≤b := hb.2
    (show radius∈A from (hcore _ ⟨by norm_num [radius],le_rfl⟩).le)
  let u := -a
  let v := b
  have hu : radius≤u := by change radius≤ -a; linarith
  have hv : radius≤v := hbD
  have hv' : 0<v := (show 0<radius by norm_num [radius]).trans_le hv
  have hai (x : ℝ) (hx : x ∈ Ioo a b) : m < H x := by
    rcases le_or_gt x (-radius) with hl|hl
    · rw [← hh.1]
      exact band_window_left_ray hp hc haD hl hx.1
    rcases le_or_gt radius x with hr|hr
    · rw [← hh.2]
      exact band_window_right_ray hp hc hr hbD hx.2
    · exact hcore x ⟨hl.le,hr.le⟩
  have hao (x : ℝ) (hx : x ∉ Icc a b) : H x < m := by
    apply lt_of_not_ge
    intro h
    exact hx ⟨ha.2 h,hb.2 h⟩
  have hGa (x : ℝ) : G {x}=0 :=
    (gaussianReal_absolutelyContinuous 0 (v:=1) one_ne_zero) (by simp)
  have hAn (x : ℝ) : ∀ᵐ t ∂G, t≠x := ae_iff.mpr (by simpa using hGa x)
  have he : f =ᵐ[G] fun x ↦ 3/2-(Icc a b).indicator (fun _ ↦ (1:ℝ)) x := by
    filter_upwards [hmC,hAn a,hAn b] with x hx hxa hxb
    by_cases h : x∈Icc a b
    · have hz := hai x ⟨lt_of_le_of_ne h.1 (Ne.symm hxa),lt_of_le_of_ne h.2 hxb⟩
      norm_num [indicator_of_mem h,hx.1 hz]
    · norm_num [indicator_of_notMem h,hx.2 (hao x h)]
  have hdef := central_deficit_interval he
  have hdef' : deficit f = G.restrict (Icc (-u) v) := by simpa [u,v] using hdef
  have hhe : window c (ratioLaw f) (-u) = window c (ratioLaw f) v := by
    change window c (ratioLaw f) (- -a) = window c (ratioLaw f) b
    rw [neg_neg]
    exact hh.1.trans hh.2.symm
  have huv : u = v := window_endpoint_balance hf hc hu hv hdef' hhe
  have hmass := deficit_mass hf
  rw [hdef',huv,measureReal_restrict_apply_univ,gaussian_centered_interval hv'.le] at hmass
  have hvc : v = centralRadius := Q_anti.injective
    (by rw [centralRadius_tail]; linarith only [hmass])
  have hac : a = -centralRadius := by
    dsimp [u,v] at huv hvc
    linarith only [huv,hvc]
  have hbc : b = centralRadius := hvc
  change f =ᵐ[G] (fun x ↦ 3/2-(Icc (-centralRadius) centralRadius).indicator (fun _ ↦ (1:ℝ)) x)
  rwa [hac,hbc] at he

theorem extremal_minimizes_closedCost {c : ℝ} (hc : 1.35 ≤ c) :
    IsMinOn (closedCost c) laws extremalRatio_norm.toLaw := by
  obtain ⟨P,hP,hmin⟩ := exists_closedCost_minimizer c
  obtain ⟨f,hf,hfe⟩ := law_has_ratio hP
  subst P
  have h := minimizing_ratio_eq hf hc hmin
  have he : hf.toLaw = extremalRatio_norm.toLaw := Subtype.ext
    (withDensity_congr_ae (h.fun_comp ENNReal.ofReal))
  rwa [he] at hmin

end
end V8.RealModel.WorstOpening
