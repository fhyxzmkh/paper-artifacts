import V8Math.TreeBudgetScale

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section

theorem roundWeight_ratio_bounds (l : ℕ) {x y : ℝ} (hx : 1 ≤ x) (hxy : x ≤ y) :
    1 ≤ roundWeight l y/roundWeight l x ∧
      roundWeight l y/roundWeight l x ≤ (y/x)^2 := by
  have hx0 : 0 < x := zero_lt_one.trans_le hx
  have hd := depthAt_mono l hx hxy
  have hdy : 0 < depthAt l y := zero_lt_one.trans_le (depthAt_one l (hx.trans hxy))
  have hpx : 0 < roundWeight l x := zero_lt_one.trans_le (roundWeight_one l hx)
  refine ⟨(one_le_div hpx).mpr (roundWeight_mono l hx hxy),?_⟩
  rw [roundWeight,roundWeight,div_pow]
  calc
    _ = (y^2/x^2)*(depthAt l x/depthAt l y) := by field_simp
    _ ≤ y^2/x^2 := mul_le_of_le_one_right (by positivity) ((div_le_one hdy).mpr hd)

theorem roundWeight_ratio_limit {ι : Type} {F : Filter ι} {x y : ι → ℝ}
    (l : ι → ℕ) (hx : ∀ᶠ i in F, 1 ≤ x i) (hy : ∀ᶠ i in F, 1 ≤ y i)
    (hrel : Tendsto (fun i => y i/x i) F (𝓝 1)) :
    Tendsto (fun i => roundWeight (l i) (y i)/roundWeight (l i) (x i)) F (𝓝 1) := by
  have hL : Tendsto (fun i => (y i/x i)^2) F (𝓝 1) := by simpa using hrel.pow 2
  have hConst : Tendsto (fun _ : ι => (1:ℝ)) F (𝓝 1) := tendsto_const_nhds
  have hX : Tendsto (fun i => min 1 ((y i/x i)^2)) F (𝓝 1) := by
    simpa using hConst.min hL
  have hY : Tendsto (fun i => max 1 ((y i/x i)^2)) F (𝓝 1) := by
    simpa using hConst.max hL
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hX hY
  · filter_upwards [hx,hy] with i hxi hyi
    rcases le_total (x i) (y i) with h|h
    · exact (min_le_left _ _).trans (roundWeight_ratio_bounds (l i) hxi h).1
    · have hh := (roundWeight_ratio_bounds (l i) hyi h).2
      have hx0 := zero_lt_one.trans_le hxi
      have hy0 := zero_lt_one.trans_le hyi
      have wX := zero_lt_one.trans_le (roundWeight_one (l i) hxi)
      have wY := zero_lt_one.trans_le (roundWeight_one (l i) hyi)
      apply (min_le_right _ _).trans
      rw [div_pow,div_le_div_iff₀ (sq_pos_of_pos hx0) wX]
      rw [div_pow,div_le_div_iff₀ wY (sq_pos_of_pos hy0)] at hh
      simpa only [mul_comm] using hh
  · filter_upwards [hx,hy] with i hxi hyi
    rcases le_total (x i) (y i) with h|h
    · exact (roundWeight_ratio_bounds (l i) hxi h).2.trans (le_max_right _ _)
    · exact ((div_le_one (zero_lt_one.trans_le (roundWeight_one (l i) hxi))).mpr
        (roundWeight_mono (l i) hyi h)).trans (le_max_left _ _)

theorem Ranks.Zone.pilot_sample_overhead {n : ℕ} {ε t : ℝ} (z : Ranks.Zone n ε t) :
    (⌈(n:ℝ)/t^2⌉₊:ℝ) ≤ 2*n/t^2 := by
  have ht := z.tp
  have hn := z.np
  have h1 : 1 ≤ (n:ℝ)/t^2 := by
    rw [le_div_iff₀ (sq_pos_of_pos ht),one_mul]
    exact (pow_le_pow_right₀ (show 1 ≤ t by linarith [z.big]) (show (2:ℕ) ≤ 4 by decide)).trans z.sample_fourth_le
  calc
    _ ≤ (n:ℝ)/t^2+1 := (Nat.ceil_lt_add_one (div_nonneg hn.le (sq_nonneg _))).le
    _ ≤ (n:ℝ)/t^2+(n:ℝ)/t^2 := add_le_add_right h1 _
    _ = _ := by ring

end
end V8.RealModel

