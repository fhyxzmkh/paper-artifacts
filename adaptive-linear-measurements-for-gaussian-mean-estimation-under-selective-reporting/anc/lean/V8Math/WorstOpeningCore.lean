import V8Math.WorstOpeningRays

open Real Filter MeasureTheory ProbabilityTheory Set
open scoped ENNReal Topology

set_option autoImplicit false
set_option maxHeartbeats 1000000

namespace V8.RealModel.WorstOpening
noncomputable section

def deficit (f : ℝ → ℝ) : Measure ℝ := ratioLaw (fun x ↦ (3/2:ℝ)-f x)

private theorem deficit_integrable {f : ℝ → ℝ} (hf : Ratio f) :
    Integrable (fun x ↦ (3/2:ℝ)-f x) G := (integrable_const _).sub hf.integrable

theorem deficit_real {f : ℝ → ℝ} (hf : Ratio f) {s : Set ℝ} (hs : MeasurableSet s) :
    (deficit f).real s = ∫ x in s, ((3/2:ℝ)-f x) ∂G := by
  have hn : 0 ≤ᵐ[G.restrict s] (fun x ↦ (3/2:ℝ)-f x) :=
    ae_of_all _ (fun x ↦ sub_nonneg.mpr (hf.bounds x).2)
  rw [deficit, ratioLaw, Measure.real_def, withDensity_apply _ hs,
    ← ofReal_integral_eq_lintegral_ofReal (deficit_integrable hf).integrableOn hn,
    ENNReal.toReal_ofReal (integral_nonneg_of_ae hn)]

theorem deficit_mass {f : ℝ → ℝ} (hf : Ratio f) : (deficit f).real univ = 1/2 := by
  rw [deficit_real hf MeasurableSet.univ, Measure.restrict_univ,
    integral_sub (integrable_const _) hf.integrable, integral_const,probReal_univ,one_smul,hf.mass]
  norm_num

theorem deficit_le {f : ℝ → ℝ} (hf : Ratio f) : deficit f ≤ G := by
  apply Measure.le_iff.mpr
  intro s hs
  rw [deficit,ratioLaw,withDensity_apply _ hs,← Measure.restrict_apply_univ]
  have hp : ∀ x, ENNReal.ofReal ((3/2:ℝ)-f x) ≤ 1 := by
    intro x
    rw [← ENNReal.ofReal_one]
    exact ENNReal.ofReal_le_ofReal (by linarith [(hf.bounds x).1])
  simpa only [lintegral_const, one_mul] using
    (lintegral_mono hp : ∫⁻ x, ENNReal.ofReal ((3/2:ℝ)-f x) ∂G.restrict s ≤
      ∫⁻ _x : ℝ, 1 ∂G.restrict s)

theorem deficit_finite {f : ℝ → ℝ} (hf : Ratio f) : IsFiniteMeasure (deficit f) :=
  ⟨lt_of_le_of_lt (Measure.le_iff'.mp (deficit_le hf) univ) (measure_lt_top _ _)⟩

theorem deficit_real_le {f : ℝ → ℝ} (hf : Ratio f) (s : Set ℝ) :
    (deficit f).real s ≤ G.real s :=
  ENNReal.toReal_mono (measure_ne_top G s) (Measure.le_iff'.mp (deficit_le hf) s)

theorem deficit_window {f : ℝ → ℝ} (hf : Ratio f) (c x : ℝ) :
    window c (ratioLaw f) x = (3/2)*window c G x-(deficit f).real (Icc (x-c) (x+c)) := by
  rw [deficit_real hf measurableSet_Icc,hf.window_eq,window,integral_sub (integrable_const _) hf.integrable.integrableOn,
    setIntegral_const,smul_eq_mul]
  ring

theorem deficit_above_median {f : ℝ → ℝ} (hf : Ratio f) {c m : ℝ}
    (hm : ∀ᵐ x ∂G, window c (ratioLaw f) x < m → f x=3/2) :
    (deficit f) {x | m ≤ window c (ratioLaw f) x}ᶜ = 0 := by
  let _ := hf.probability
  let A := {x | m ≤ window c (ratioLaw f) x}
  have hA : MeasurableSet A := measurableSet_le measurable_const (window_measurable c (ratioLaw f))
  rw [show {x | m ≤ window c (ratioLaw f) x}ᶜ = Aᶜ from rfl, deficit, ratioLaw,
    withDensity_apply _ hA.compl]
  have he : (fun x ↦ ENNReal.ofReal ((3/2:ℝ)-f x)) =ᵐ[G.restrict Aᶜ] (fun _ ↦ 0) := by
    filter_upwards [ae_restrict_of_ae (s:=Aᶜ) hm, ae_restrict_mem hA.compl] with x hx hy
    have hh : window c (ratioLaw f) x < m := lt_of_not_ge hy
    simp [hx hh]
  rw [lintegral_congr_ae he,lintegral_zero]

theorem central_radius_exists : ∃ z ∈ Ioo (0.67:ℝ) 0.675, Q z = 1/4 := by
  have hA := LocalRisk.private_gridBox (i:=134) (by decide)
  have hB := LocalRisk.private_gridBox (i:=135) (by decide)
  have hAq : LocalRisk.tableTail 134 = (0.2514288950953:ℚ) := by decide +kernel
  have hBq : LocalRisk.tableTail 135 = (0.2498378824718:ℚ) := by decide +kernel
  rw [hAq] at hA
  rw [hBq] at hB
  have hA' := hA.2.2.1
  have hB' := hB.2.2.2
  push_cast at hA' hB'
  norm_num at hA' hB'
  have ha : 1/4 < Q 0.67 := by
    norm_num
    linarith only [hA']
  have hb : Q 0.675 < 1/4 := by
    norm_num
    linarith only [hB']
  have hC : Continuous Q := continuous_iff_continuousAt.mpr (fun x ↦ (dQ x).continuousAt)
  have hI : OrdConnected (Q '' Icc (0.67:ℝ) 0.675) :=
    (isPreconnected_Icc.image Q hC.continuousOn).ordConnected
  obtain ⟨z,hz,he⟩ := hI.out
    (show Q 0.675 ∈ Q '' Icc (0.67:ℝ) 0.675 from ⟨0.675,by norm_num,rfl⟩)
    (show Q 0.67 ∈ Q '' Icc (0.67:ℝ) 0.675 from ⟨0.67,by norm_num,rfl⟩)
    (show (1:ℝ)/4 ∈ Icc (Q 0.675) (Q 0.67) from ⟨hb.le,ha.le⟩)
  refine ⟨z,⟨Q_anti.lt_iff_gt.mp ?_, Q_anti.lt_iff_gt.mp ?_⟩,he⟩
  · rwa [he]
  · rwa [he]

def centralRadius := Classical.choose central_radius_exists

theorem centralRadius_bounds : centralRadius ∈ Ioo (0.67:ℝ) 0.675 :=
  (Classical.choose_spec central_radius_exists).1

theorem centralRadius_tail : Q centralRadius = 1/4 :=
  (Classical.choose_spec central_radius_exists).2

theorem centralRadius_gt_06744 : (0.6744:ℝ)<centralRadius := by
  have hB := LocalRisk.private_gridBox (i:=135) (by decide)
  have hBp : LocalRisk.tablePhi 135 = (0.3176671847151:ℚ) := by decide +kernel
  have hBq : LocalRisk.tableTail 135 = (0.2498378824718:ℚ) := by decide +kernel
  rw [hBp,hBq] at hB
  have hp := hB.1
  have hq := hB.2.2.1
  push_cast at hp hq
  norm_num at hp hq
  obtain ⟨y,hy,he⟩ := exists_hasDerivAt_eq_slope Q (fun x ↦ -phi x)
    (show (0.6744:ℝ)<0.675 by norm_num)
    (fun x _ ↦ (dQ x).continuousAt.continuousWithinAt) (fun x _ ↦ dQ x)
  have hy₀ : 0≤y := (show (0:ℝ)≤0.6744 by norm_num).trans hy.1.le
  have hyphi := phi_anti_nonneg hy₀ hy.2.le
  have h : (0.675-0.6744)*phi 0.675 ≤ Q 0.6744-Q 0.675 := by
    have he' : phi y = (Q 0.6744-Q 0.675)/(0.675-0.6744) := by
      calc
        phi y = -((Q 0.675-Q 0.6744)/(0.675-0.6744)) := by rw [←he,neg_neg]
        _ = _ := by rw [←neg_div,neg_sub]
    rw [he'] at hyphi
    rw [mul_comm]
    exact (le_div_iff₀ (by norm_num : (0:ℝ)<0.675-0.6744)).mp hyphi
  apply Q_anti.lt_iff_gt.mp
  rw [centralRadius_tail]
  norm_num at h ⊢
  linarith only [hp,hq,h]

theorem gaussian_centered_interval {v : ℝ} (hv : 0 ≤ v) :
    G.real (Icc (-v) v) = 1-2*Q v := by
  rw [gaussian_interval (by linarith), normalCDF_reflection]
  unfold normalCDF
  ring

private theorem deficit_misses {f : ℝ → ℝ} (hf : Ratio f)
    {B W J : Set ℝ} (hW : MeasurableSet W)
    (hD : deficit f Bᶜ = 0) (hJ : Wᶜ ⊆ Bᶜ ∪ J) :
    (deficit f).real W ≥ 1/2-G.real J := by
  let _ := deficit_finite hf
  have hsub : deficit f Wᶜ ≤ deficit f J := by
    calc
      _ ≤ deficit f (Bᶜ ∪ J) := measure_mono hJ
      _ ≤ deficit f Bᶜ + deficit f J := measure_union_le _ _
      _ = _ := by rw [hD,zero_add]
  have hm := ENNReal.toReal_mono (measure_ne_top (deficit f) J) hsub
  change (deficit f).real Wᶜ ≤ (deficit f).real J at hm
  rw [measureReal_compl hW, deficit_mass hf] at hm
  linarith only [hm,deficit_real_le hf J]

private theorem band_core_at_site {f : ℝ → ℝ} {c m : ℝ}
    (hf : Ratio f) (hc : 1.35 ≤ c)
    (hm : 0 < m)
    (hmed : ∀ᵐ x ∂G, window c (ratioLaw f) x < m → f x = 3/2)
    (hsup : Set.Nonempty {x | m ≤ window c (ratioLaw f) x}) :
    ∀ x ∈ Icc (-radius) radius, m < window c (ratioLaw f) x := by
  let H := window c (ratioLaw f)
  let A := {x | m ≤ H x}
  let _ := deficit_finite hf
  have hp := mem_laws.mp hf.mem_laws
  have hc' : 0 < c := by linarith
  have hA := level_isCompact hp hc'.le hm
  obtain ⟨s,hs,hmax⟩ := hA.exists_isMaxOn hsup continuous_abs.continuousOn
  let v := |s|
  let B := Icc (-v) v
  have hv : 0 ≤ v := abs_nonneg _
  have hsA : A ⊆ B := fun x hx ↦ abs_le.mp (hmax hx)
  have hD : deficit f Bᶜ = 0 :=
    measure_mono_null (compl_subset_compl.mpr hsA) (deficit_above_median hf hmed)
  have hDb : (deficit f).real B = 1/2 := by
    have he := measureReal_compl (μ:=deficit f) (measurableSet_Icc (a:=-v) (b:=v))
    change (deficit f).real Bᶜ = (deficit f).real univ-(deficit f).real B at he
    rw [Measure.real_def _ Bᶜ,hD,ENNReal.toReal_zero,deficit_mass hf] at he
    linarith only [he]
  have hvr : radius < v := by
    have h := deficit_real_le hf B
    rw [hDb,show G.real B = 1-2*Q v from gaussian_centered_interval hv] at h
    have hQ : Q v ≤ Q centralRadius := by rw [centralRadius_tail]; linarith only [h]
    exact (show radius < centralRadius by unfold radius; linarith [centralRadius_bounds.1]).trans_le
      (Q_anti.le_iff_ge.mp hQ)
  have hGauss (x : ℝ) : window c G x = window c G |x| := by
    rcases abs_choice x with h|h
    · rw [h]
    · rw [h,gaussian_window_even hc'.le]
  have hsite : H s < (3/2)*window c G radius-1/2 := by
    change window c (ratioLaw f) s < _
    rw [deficit_window hf,hGauss s]
    change (3/2)*window c G v-(deficit f).real (Icc (s-c) (s+c)) <
      (3/2)*window c G radius-1/2
    have hGs := gaussian_window_strictAnti hc' (show 0≤radius by norm_num [radius]) hv hvr
    rcases le_or_gt (2*v) c with hcv|hcv
    · have hinc : B ⊆ Icc (s-c) (s+c) := by
        intro x hx
        have hS := abs_le.mp (show |s|≤v from le_rfl)
        exact ⟨by linarith only [hx.1,hS.2,hcv],by linarith only [hx.2,hS.1,hcv]⟩
      have hh := measureReal_mono (μ:=deficit f) hinc
      rw [hDb] at hh
      linarith only [hh,hGs]
    · have hW (J : Set ℝ) (hJ : (Icc (s-c) (s+c))ᶜ ⊆ Bᶜ ∪ J)
          (hG : G.real J = normalCDF (v-c)-normalCDF (-v)) :
          (deficit f).real (Icc (s-c) (s+c)) ≥ 1/2 - (normalCDF (v-c)-normalCDF (-v)) := by
        rw [←hG]
        exact deficit_misses hf measurableSet_Icc hD hJ
      have hsigned : v = s ∨ v = -s := abs_choice s
      have hh : (deficit f).real (Icc (s-c) (s+c)) ≥
          1/2 - (normalCDF (v-c)-normalCDF (-v)) := by
        rcases hsigned with he|he
        · apply hW (Icc (-v) (v-c)) _ (gaussian_interval (by linarith))
          intro x hx
          rcases em (x∈B) with hb|hb
          · right
            have hxb : x≤s+c := by have hb' := hb.2; linarith only [hb',he,hc']
            have ht : x < s-c := lt_of_not_ge fun hl ↦ hx ⟨hl,hxb⟩
            exact ⟨hb.1,by linarith only [ht,he]⟩
          · exact Or.inl hb
        · apply hW (Icc (c-v) v) ?_ ?_
          · intro x hx
            rcases em (x∈B) with hb|hb
            · right
              have hxb : s-c≤x := by have hb' := hb.1; linarith only [hb',he,hc']
              have ht : s+c < x := lt_of_not_ge fun hu ↦ hx ⟨hxb,hu⟩
              exact ⟨by linarith only [ht,he],hb.2⟩
            · exact Or.inl hb
          · rw [gaussian_interval (by linarith),show c-v = -(v-c) by ring,
              normalCDF_reflection,normalCDF_reflection]
            ring
      have hG := envelope_comparison hc v
      rw [gaussian_window_formula hc'.le,gaussian_window_formula hc'.le]
      unfold normalCDF at hh
      rw [show v-c = -(c-v) by ring,standardG_tail_symmetry,standardG_tail_symmetry] at hh
      linarith only [hG,hh,(Q_pos (c+v)).le]
  intro x hx
  have hg : window c G radius ≤ window c G x := by
    rw [hGauss x]
    exact (gaussian_window_strictAnti hc').antitoneOn (mem_Ici.mpr (abs_nonneg _))
      (show 0≤radius by norm_num [radius]) (abs_le.mpr hx)
  have hDlow := measureReal_mono (μ:=deficit f)
    (subset_univ (Icc (x-c) (x+c)))
  rw [deficit_mass hf] at hDlow
  have hh := deficit_window hf c x
  change m ≤ H s at hs
  show m < window c (ratioLaw f) x
  linarith only [hs,hsite,hg,hDlow,hh]

theorem closedCost_core {f : ℝ → ℝ} {c m : ℝ}
    (hf : Ratio f) (hc : 1.35 ≤ c) (hm : 0 < m)
    (hmed : ∀ᵐ x ∂G, window c (ratioLaw f) x < m → f x = 3/2) :
    ∀ x ∈ Icc (-radius) radius, m < window c (ratioLaw f) x := by
  apply band_core_at_site hf hc hm hmed
  by_contra! h
  have he : {x | m ≤ window c (ratioLaw f) x} = ∅ := h
  have hD := deficit_above_median hf hmed
  rw [he,compl_empty] at hD
  have hmass := deficit_mass hf
  rw [Measure.real_def,hD,ENNReal.toReal_zero] at hmass
  norm_num at hmass

end
end V8.RealModel.WorstOpening
