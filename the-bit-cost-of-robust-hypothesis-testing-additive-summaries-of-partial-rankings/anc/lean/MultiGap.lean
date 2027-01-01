import MultiRational
open Finset Module Filter Topology
open scoped Classical
noncomputable section
namespace Certificate
namespace Wd
variable {k : ℕ} {E : Type} [Fintype E]

variable {J I K : Type} [Fintype J] [Fintype I] {D : Instance I E K}

theorem gap_open (D : Instance I E K) :
    IsOpen {x : (J → Vec E) × Vec J | ∀ i, ∃ z : E → ℚ, fillable D.y D.W i (ratVec z) ∧
      0 < pairing x.2 (probes x.1 (ratVec z - col D.R i))} := by
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  change ∀ᶠ y : (J → Vec E) × Vec J in 𝓝 x, ∀ i, ∃ z : E → ℚ,
    fillable D.y D.W i (ratVec z) ∧ 0 < pairing y.2 (probes y.1 (ratVec z - col D.R i))
  apply eventually_all.mpr
  intro i
  obtain ⟨z,hz,hp⟩ := hx i
  have hc : Continuous (fun y : (J → Vec E) × Vec J =>
      pairing y.2 (probes y.1 (ratVec z - col D.R i))) := by
    simp only [pair_eq,probes,LinearMap.pi_apply]
    fun_prop
  filter_upwards [hc.continuousAt.eventually (lt_mem_nhds hp)] with y hy
  exact ⟨z,hz,hy⟩

theorem approximate_gap {A : J → Vec E} (hg : strictGap D A) :
    ∃ B : J → E → ℚ, strictGap D (rationalRows B) := by
  have h := generalized_tube_lemma (isCompact_singleton (x := A))
    (isCompact_sphere (0 : Vec J) 1) (gap_open D)
  obtain ⟨U,V,hu,_,ha,hv,hp⟩ := h (by
    rintro ⟨x,v⟩ ⟨hx,hw⟩
    have he : x = A := hx
    have hn : v ≠ 0 := by
      intro hh
      change v ∈ Metric.sphere (0 : Vec J) 1 at hw
      simp [hh] at hw
    subst x
    exact fun i => hg i v hn)
  obtain ⟨ε,hε,hs⟩ := Metric.isOpen_iff.mp hu A (ha (Set.mem_singleton _))
  have hq (j : J) (e : E) : ∃ q : ℚ, dist (A j e) (q:ℝ) < ε :=
    Metric.denseRange_iff.mp Rat.denseRange_cast _ ε hε
  choose B hb using hq
  have hm : rationalRows B ∈ U := by
    apply hs
    rw [Metric.mem_ball,dist_comm,dist_pi_lt_iff hε]
    intro j
    rw [dist_pi_lt_iff hε];exact hb j
  refine ⟨B,?_⟩
  intro i v hne
  have hnorm := norm_pos_iff.mpr hne
  let w := ‖v‖⁻¹ • v
  have hw : w ∈ Metric.sphere (0 : Vec J) 1 := by
    rw [Metric.mem_sphere,dist_zero_right]
    simp [w,norm_smul,hnorm.ne']
  obtain ⟨z,hz,hz'⟩ := hp (show (rationalRows B,w) ∈ U ×ˢ V from ⟨hm,hv hw⟩) i
  refine ⟨z,hz,?_⟩
  change 0 < pairing w _ at hz'
  unfold w at hz'
  rw [dot_sym,map_smul,smul_eq_mul] at hz'
  rw [dot_sym]
  exact pos_of_mul_pos_right hz' (inv_nonneg.mpr hnorm.le)

theorem multi_save [Nonempty I] {A : J → Vec E} (hg : strictGap D A) :
    rationalRank D.M D.y + Fintype.card J ≤ finrank ℝ D.W := by
  obtain ⟨_,h⟩ := approximate_gap hg
  exact multi_rational h

#print axioms approximate_gap
#print axioms multi_save
end Wd
end Certificate