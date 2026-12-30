import Paper.CompactSupport

set_option autoImplicit false

namespace Paper

open Set Topology Filter
open scoped NNReal

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strict_unit_compactSupport_of_mem_interior {K : Set E} (hK : IsCompact K)
    (hne : K.Nonempty) {x : E} (hx : x ∈ interior K) (l : StrongDual ℝ E) (hl : ‖l‖ = 1) :
    l x < compactSupport K l := by
  have hl₀ : l ≠ 0 := by
    intro h
    simp [h] at hl
  have hex : ∃ v : E, l v ≠ 0 := by
    by_contra! h
    apply hl₀
    ext v
    exact h v
  obtain ⟨r,hr,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp hx)
  obtain ⟨v,hv⟩ := hex
  let w := l v • v
  let a := r/(‖w‖+1)
  have ha : 0 < a := by unfold a; positivity
  have hnorm : ‖a • w‖ < r := by
    rw [norm_smul,Real.norm_eq_abs,abs_of_pos ha]
    unfold a
    rw [div_mul_eq_mul_div]
    exact (div_lt_iff₀ (by positivity)).2 (by linarith)
  have hy : x+a • w ∈ K := hball (by
    rw [Metric.mem_ball,dist_eq_norm,add_comm x,add_sub_cancel_right]
    exact hnorm)
  have hw : 0 < l w := by
    unfold w
    rw [map_smul,smul_eq_mul,← sq]
    exact sq_pos_of_ne_zero hv
  have hc := (compactSupport_isGreatest hK hne l).2 ⟨x+a • w, hy, rfl⟩
  rw [map_add,map_smul,smul_eq_mul] at hc
  linarith [mul_pos ha hw]

theorem compactSupport_tendstoUniformlyOn_of_tendsto
    {ι : Type*} {u : Filter ι} {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {K' : ι → Set E} (hc : ∀ i, IsCompact (K' i)) (hn : ∀ i, (K' i).Nonempty)
    {B : ℝ≥0} (hb : ∀ x ∈ K, ‖x‖ ≤ (B : ℝ)) (hb' : ∀ i x, x ∈ K' i → ‖x‖ ≤ (B : ℝ))
    (hlim : ∀ l : StrongDual ℝ E, Tendsto (fun i => compactSupport (K' i) l) u (𝓝 (compactSupport K l)))
    {S : Set (StrongDual ℝ E)} (hS : TotallyBounded S) :
    TendstoUniformlyOn (fun i => compactSupport (K' i)) (compactSupport K) u S := by
  classical
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  let r := ε/(3*((B : ℝ)+1))
  have hr : 0 < r := by unfold r; positivity
  have hrB : (B : ℝ)*r ≤ ε/3 := by
    calc
      _ ≤ ((B : ℝ)+1)*r := mul_le_mul_of_nonneg_right (by linarith) hr.le
      _ = _ := by
        unfold r
        have hnz : (B : ℝ)+1 ≠ 0 := by positivity
        field_simp
  obtain ⟨t,ht,hcover⟩ := Metric.totallyBounded_iff.mp hS r hr
  have hevent : ∀ᶠ i in u, ∀ y ∈ t, dist (compactSupport (K' i) y) (compactSupport K y) < ε/3 := by
    apply ht.eventually_all.mpr
    intro y _
    exact (Metric.tendsto_nhds.mp (hlim y)) _ (by positivity)
  filter_upwards [hevent] with i hi x hx
  have hcover' := hcover hx
  obtain ⟨y,hy,hxy⟩ := (mem_iUnion₂.mp hcover')
  have hd : dist x y < r := hxy
  have hdl := (compactSupport_lipschitz hK hne hb).dist_le_mul x y
  have hdr := (compactSupport_lipschitz (hc i) (hn i) (hb' i)).dist_le_mul x y
  have hmul := mul_le_mul_of_nonneg_left hd.le (NNReal.coe_nonneg B)
  have h1 := hdl.trans (hmul.trans hrB)
  have h2 := hdr.trans (hmul.trans hrB)
  have htri₁ := dist_triangle (compactSupport (K' i) x) (compactSupport (K' i) y) (compactSupport K x)
  have htri₂ := dist_triangle (compactSupport (K' i) y) (compactSupport K y) (compactSupport K x)
  rw [dist_comm (compactSupport K y) (compactSupport K x)] at htri₂
  rw [dist_comm]
  linarith [hi y hy]

theorem eventually_mem_of_uniform_compactSupport [ProperSpace (StrongDual ℝ E)]
    {ι : Type*} {u : Filter ι} {K : Set E} (hK : IsCompact K) (hne : K.Nonempty)
    {K' : ι → Set E} (hc : ∀ i, IsCompact (K' i)) (hn : ∀ i, (K' i).Nonempty)
    (hconv : ∀ i, Convex ℝ (K' i)) {x : E} (hx : x ∈ interior K)
    (hlim : TendstoUniformlyOn (fun i => compactSupport (K' i)) (compactSupport K) u
      (Metric.sphere (0 : StrongDual ℝ E) 1)) :
    ∀ᶠ i in u, x ∈ K' i := by
  let S := Metric.sphere (0 : StrongDual ℝ E) 1
  let gap (l : StrongDual ℝ E) := compactSupport K l-l x
  by_cases hs : S.Nonempty
  · have hg : Continuous gap := (compactSupport_continuous hK hne).sub (by fun_prop)
    obtain ⟨l,hl,hmin⟩ := (isCompact_sphere (0 : StrongDual ℝ E) (1 : ℝ)).exists_isMinOn hs hg.continuousOn
    have hp : 0 < gap l := sub_pos.mpr (strict_unit_compactSupport_of_mem_interior hK hne hx
      l (mem_sphere_zero_iff_norm.mp hl))
    filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hlim) (gap l) hp] with i hi
    apply mem_of_unit_compactSupport_le (hc i) (hn i) (hconv i)
    intro g hgn
    have hgm : g ∈ S := mem_sphere_zero_iff_norm.mpr hgn
    have hb : gap l ≤ gap g := hmin hgm
    have hd := hi g hgm
    rw [Real.dist_eq] at hd
    unfold gap at hb hd
    have hlow := (abs_lt.mp hd).2
    linarith
  · exact Filter.Eventually.of_forall fun i => mem_of_unit_compactSupport_le (hc i) (hn i) (hconv i)
      (fun l hl => (hs ⟨l,mem_sphere_zero_iff_norm.mpr hl⟩).elim)

end Paper

