import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension

set_option autoImplicit false

namespace Paper

open Set Topology Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

noncomputable def compactSupport (K : Set E) (l : StrongDual ℝ E) : ℝ :=
  sSup (l '' K)

theorem compactSupport_isGreatest {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (l : StrongDual ℝ E) : IsGreatest (l '' K) (compactSupport K l) := by
  obtain ⟨x,hx,hmax⟩ := hK.exists_isMaxOn hne l.continuous.continuousOn
  have hg : IsGreatest (l '' K) (l x) := ⟨⟨x,hx,rfl⟩, by
    rintro _ ⟨y,hy,rfl⟩
    exact hmax hy⟩
  simpa only [compactSupport, hg.csSup_eq] using hg

theorem mem_of_compactSupport_le {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {x : E} (hx : ∀ l : StrongDual ℝ E, l x ≤ compactSupport K l) :
    x ∈ K := by
  by_contra h
  obtain ⟨l,u,hsep,hux⟩ := geometric_hahn_banach_closed_point hconv hK.isClosed h
  obtain ⟨y,hy,he⟩ := (compactSupport_isGreatest hK hne l).1
  exact (lt_irrefl (l x)) ((hx l).trans_lt (he ▸ (hsep y hy).trans hux))

theorem compactSupport_lipschitz {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {B : ℝ≥0} (hb : ∀ x ∈ K, ‖x‖ ≤ (B : ℝ)) :
    LipschitzWith B (compactSupport K) := by
  apply LipschitzWith.of_dist_le_mul
  intro l g
  have hone (l g : StrongDual ℝ E) :
      compactSupport K l-compactSupport K g ≤ (B : ℝ)*‖l-g‖ := by
    obtain ⟨x,hx,he⟩ := (compactSupport_isGreatest hK hne l).1
    have hg := (compactSupport_isGreatest hK hne g).2 (show g x ∈ g '' K from ⟨x,hx,rfl⟩)
    have hl : l x-g x ≤ (B : ℝ)*‖l-g‖ := by
      change (l-g) x ≤ _
      calc
        _ ≤ ‖(l-g) x‖ := le_abs_self _
        _ ≤ ‖l-g‖*‖x‖ := (l-g).le_opNorm x
        _ ≤ _ := by
          rw [mul_comm (B : ℝ)]
          exact mul_le_mul_of_nonneg_left (hb x hx) (norm_nonneg _)
    rw [← he]
    linarith
  rw [dist_eq_norm,dist_eq_norm,Real.norm_eq_abs,abs_le]
  refine ⟨?_,hone l g⟩
  have ht := hone g l
  rw [norm_sub_rev] at ht
  linarith

theorem compactSupport_continuous {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) :
    Continuous (compactSupport K) := by
  obtain ⟨B,hB⟩ := (Metric.isBounded_iff_subset_closedBall (0 : E)).1 hK.isBounded
  exact (compactSupport_lipschitz hK hne (B := ⟨max 0 B,le_max_left _ _⟩)
    (fun x hx => ((mem_closedBall_zero_iff).1 (hB hx)).trans (le_max_right _ _))).continuous

private theorem compactSupport_pos_smul {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {a : ℝ} (ha : 0 < a) (l : StrongDual ℝ E) : compactSupport K (a • l) = a*compactSupport K l := by
  obtain ⟨x,hx,he⟩ := (compactSupport_isGreatest hK hne l).1
  have hg : IsGreatest ((a • l) '' K) (a*compactSupport K l) := by
    constructor
    · exact ⟨x,hx,by simp [he]⟩
    · rintro _ ⟨y,hy,rfl⟩
      exact mul_le_mul_of_nonneg_left ((compactSupport_isGreatest hK hne l).2 ⟨y,hy,rfl⟩) ha.le
  exact hg.csSup_eq

theorem mem_of_unit_compactSupport_le {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    (hconv : Convex ℝ K) {x : E}
    (hx : ∀ l : StrongDual ℝ E, ‖l‖ = 1 → l x ≤ compactSupport K l) :
    x ∈ K := by
  apply mem_of_compactSupport_le hK hne hconv
  intro l
  by_cases hl : l = 0
  · subst l
    obtain ⟨x,hx⟩ := hne
    exact (compactSupport_isGreatest hK ⟨x,hx⟩ 0).2 ⟨x,hx,rfl⟩
  · have hp : 0 < ‖l‖ := norm_pos_iff.mpr hl
    have hn : ‖‖l‖⁻¹ • l‖ = 1 := by
      rw [norm_smul,Real.norm_eq_abs,abs_of_pos (inv_pos.mpr hp),inv_mul_cancel₀ hp.ne']
    specialize hx (‖l‖⁻¹ • l) hn
    rw [compactSupport_pos_smul hK hne (inv_pos.mpr hp)] at hx
    exact (mul_le_mul_iff_of_pos_left (inv_pos.mpr hp)).1 hx

theorem mem_interior_of_strict_unit_compactSupport [ProperSpace (StrongDual ℝ E)]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    {x : E} (hx : ∀ l : StrongDual ℝ E, ‖l‖ = 1 → l x < compactSupport K l) :
    x ∈ interior K := by
  let S := Metric.sphere (0 : StrongDual ℝ E) 1
  by_cases hs : S.Nonempty
  · let q (l : StrongDual ℝ E) := compactSupport K l-l x
    have hcont : Continuous q := (compactSupport_continuous hK hne).sub (by fun_prop)
    obtain ⟨l,hl,hmin⟩ := (isCompact_sphere (0 : StrongDual ℝ E) (1 : ℝ)).exists_isMinOn hs hcont.continuousOn
    have hl₁ : ‖l‖ = 1 := mem_sphere_zero_iff_norm.mp hl
    have hpos : 0 < q l := sub_pos.mpr (hx l hl₁)
    rw [mem_interior_iff_mem_nhds,Metric.mem_nhds_iff]
    refine ⟨q l,hpos,?_⟩
    intro y hy
    apply mem_of_unit_compactSupport_le hK hne hconv
    intro g hg
    have hgm : g ∈ S := mem_sphere_zero_iff_norm.mpr hg
    have ht : g y-g x ≤ ‖y-x‖ := by
      rw [← g.map_sub]
      exact (le_abs_self _).trans (by simpa only [hg,one_mul,Real.norm_eq_abs] using g.le_opNorm (y-x))
    have hball : ‖y-x‖ < q l := by simpa only [Metric.mem_ball,dist_eq_norm] using hy
    have hle : q l ≤ q g := hmin hgm
    unfold q at hle
    linarith
  · have hu : K = univ := by
      apply eq_univ_iff_forall.mpr
      intro y
      apply mem_of_unit_compactSupport_le hK hne hconv
      intro l hl
      exact (hs ⟨l,mem_sphere_zero_iff_norm.mpr hl⟩).elim
    simp [hu]

theorem limit_mem_of_compactSupport {ι : Type*} {u : Filter ι} [NeBot u]
    {K : Set E} (hK : IsCompact K) (hne : K.Nonempty) (hconv : Convex ℝ K)
    {K' : ι → Set E} (hc : ∀ i, IsCompact (K' i)) (hn : ∀ i, (K' i).Nonempty)
    {f : ι → E} {x : E} (hf : Tendsto f u (𝓝 x)) (hmem : ∀ᶠ i in u, f i ∈ K' i)
    (hconvSupport : ∀ l : StrongDual ℝ E,
      Tendsto (fun i => compactSupport (K' i) l) u (𝓝 (compactSupport K l))) :
    x ∈ K := by
  apply mem_of_compactSupport_le hK hne hconv
  intro l
  apply le_of_tendsto_of_tendsto (l.continuous.continuousAt.tendsto.comp hf) (hconvSupport l)
  filter_upwards [hmem] with i hi
  exact (compactSupport_isGreatest (hc i) (hn i) l).2 ⟨f i,hi,rfl⟩

end Paper

