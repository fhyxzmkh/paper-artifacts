import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

set_option autoImplicit false

namespace Paper

open Set Filter Topology

/-- Choose an eventually feasible point at every population size while the
chosen point tends to the extremal Gaussian gain. -/
theorem exists_diagonal_gain {M : ℝ} (hM : 0 < M) (P : ℕ → ℝ → Prop)
    (hP : ∀ m ∈ Ioo (0 : ℝ) M, ∀ᶠ T : ℕ in atTop, P T m) :
    ∃ m : ℕ → ℝ, Tendsto m atTop (𝓝 M) ∧
      ∀ᶠ T : ℕ in atTop, m T ∈ Ioo (0 : ℝ) M ∧ P T (m T) := by
  classical
  let a (j : ℕ) := M-M/((j : ℝ)+2)
  have ha_mem (j : ℕ) : a j ∈ Ioo (0 : ℝ) M := by
    have hd : 0 < (j : ℝ)+2 := by positivity
    have hlt : M/((j : ℝ)+2) < M := by
      apply (div_lt_iff₀ hd).2
      nlinarith [mul_nonneg hM.le (Nat.cast_nonneg j : (0 : ℝ) ≤ (j : ℝ))]
    exact ⟨sub_pos.mpr hlt,sub_lt_self _ (div_pos hM hd)⟩
  have ha : Tendsto a atTop (𝓝 M) := by
    have hden : Tendsto (fun j : ℕ => (j : ℝ)+2) atTop atTop := by
      have hc : Tendsto (fun j : ℕ => (j : ℝ)) atTop atTop := tendsto_natCast_atTop_atTop
      apply tendsto_atTop.2
      intro b
      filter_upwards [tendsto_atTop.1 hc b] with j hj
      linarith
    have hd : Tendsto (fun j : ℕ => M/((j : ℝ)+2)) atTop (𝓝 0) :=
      tendsto_const_nhds.div_atTop hden
    simpa only [sub_zero] using tendsto_const_nhds.sub hd
  let A (T : ℕ) := (Finset.range (T+1)).filter (fun j => P T (a j))
  let s (T : ℕ) := if h : (A T).Nonempty then (A T).max' h else 0
  have hEa (j : ℕ) : ∀ᶠ T in atTop, j ∈ A T := by
    filter_upwards [eventually_ge_atTop j, hP (a j) (ha_mem j)] with T hj hP'
    exact Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (by omega),hP'⟩
  have hs : Tendsto s atTop atTop := by
    apply tendsto_atTop.2
    intro j
    filter_upwards [hEa j] with T hj
    let h : (A T).Nonempty := ⟨j,hj⟩
    unfold s
    rw [dite_eq_left h]
    exact Finset.le_max' (A T) j hj
  refine ⟨a ∘ s,ha.comp hs,?_⟩
  filter_upwards [hEa 0] with T hT
  have h : (A T).Nonempty := ⟨0,hT⟩
  have hm : s T ∈ A T := by
    unfold s
    rw [dite_eq_left h]
    exact Finset.max'_mem _ h
  exact ⟨ha_mem _,(Finset.mem_filter.mp hm).2⟩

end Paper

