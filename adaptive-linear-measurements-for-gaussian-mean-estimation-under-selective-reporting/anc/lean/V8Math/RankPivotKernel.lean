import V8Math.PivotBetaKernel
import V8Math.PivotCorrelation

open Real MeasureTheory ProbabilityTheory Filter Set
open scoped RealInnerProductSpace ENNReal
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel.Ranks
noncomputable section

def unitValue (x : ℝ) : PivotInterval :=
  ⟨max 0 (min 1 x),le_max_left _ _,max_le zero_le_one (min_le_left _ _)⟩

theorem unitValue_eq {x : ℝ} (hx : x ∈ Icc 0 1) : (unitValue x : ℝ) = x := by
  simp only [unitValue,min_eq_right hx.2,max_eq_right hx.1]

theorem unitValue_meas : Measurable unitValue := by
  apply Measurable.subtype_mk
  fun_prop

def unitRank {N : ℕ} (r : Fin N) (u : Reports N) : PivotInterval :=
  unitValue (order r u)

theorem unitRank_meas {N : ℕ} (r : Fin N) : Measurable (unitRank r) :=
  unitValue_meas.comp (order_meas r)

def unitRankLaw {N : ℕ} (r : Fin N) : Measure PivotInterval :=
  (uniformSample N).map (unitRank r)

instance unitRankLaw_prob {N : ℕ} (r : Fin N) : IsProbabilityMeasure (unitRankLaw r) :=
  (Measure.isProbabilityMeasure_map_iff (unitRank_meas r).aemeasurable).mpr inferInstance

theorem unitRank_preserving {N : ℕ} (r : Fin N) :
    MeasurePreserving (unitRank r) (uniformSample N) (unitRankLaw r) :=
  ⟨unitRank_meas r,rfl⟩

private theorem rank_law_symmetric {N : ℕ} (r : Fin N) :
    (uniformSample N).map (fun u => (unitRank r u,unitRank r (mirror u))) =
      (uniformSample N).map (fun u => (unitRank r (mirror u),unitRank r u)) := by
  let h (u : Reports N) := (unitRank r u,unitRank r (mirror u))
  have mh : Measurable h := (unitRank_meas r).prodMk ((unitRank_meas r).comp (mirror_law N).measurable)
  have he : (fun u : Reports N => (unitRank r (mirror u),unitRank r u)) = h ∘ mirror := by
    funext u
    have hm : mirror (mirror u) = u := by funext i; simp [mirror]
    simp [h,hm]
  rw [he,← Measure.map_map mh (mirror_law N).measurable,(mirror_law N).map_eq]

theorem rank_pivot_power {n : ℕ} (r : Fin (n+2)) (hrs : r < r.rev) (p : Polynomial ℝ) (q : ℕ) :
    (∫ u, p.eval (unitRank r u:ℝ)*(unitRank r (mirror u):ℝ)^q ∂uniformSample (n+2)) =
      densityPower (n-r.val) r.val q *
        (∫ u, p.eval (unitRank r u:ℝ)*(1-(unitRank r u:ℝ))^q ∂uniformSample (n+2)) := by
  let a := r.val
  let b := r.rev.val-1
  let f (x y : ℝ) := p.eval (unitValue x:ℝ)*(unitValue (1-y):ℝ)^q
  let g (x _ : ℝ) := p.eval (unitValue x:ℝ)*(1-(unitValue x:ℝ))^q
  have hb : b = n-a := by unfold b a; simp [Fin.val_rev]; omega
  have hab : a ≤ b := by unfold a b; omega
  have hbn : b ≤ n := by omega
  have mf : Measurable (fun z : ℝ × ℝ => f z.1 z.2) := by
    unfold f
    apply Measurable.mul
    · exact ((p.toContinuousMapOn (Icc (0:ℝ) 1)).continuous.measurable.comp unitValue_meas).comp measurable_fst
    · exact (measurable_subtypeVal.comp (unitValue_meas.comp (measurable_const.sub measurable_snd))).pow_const q
  have mg : Measurable (fun z : ℝ × ℝ => g z.1 z.2) := by
    unfold g
    apply Measurable.mul
    · exact ((p.toContinuousMapOn (Icc (0:ℝ) 1)).continuous.measurable.comp unitValue_meas).comp measurable_fst
    · exact (measurable_const.sub (measurable_subtypeVal.comp (unitValue_meas.comp measurable_fst))).pow_const q
  let C := ‖p.toContinuousMapOn (Icc (0:ℝ) 1)‖
  have hC (x : PivotInterval) : |p.eval (x:ℝ)| ≤ C := by
    exact (Real.norm_eq_abs _ ▸ ContinuousMap.norm_coe_le_norm (p.toContinuousMapOn (Icc (0:ℝ) 1)) x)
  have hfl (x y : ℝ) : |f x y| ≤ C := by
    unfold f
    rw [abs_mul,abs_of_nonneg (pow_nonneg (unitValue (1-y)).2.1 _)]
    exact (mul_le_of_le_one_right (abs_nonneg _) (pow_le_one₀ (unitValue (1-y)).2.1 (unitValue (1-y)).2.2)).trans (hC _)
  have hgl (x y : ℝ) : |g x y| ≤ C := by
    unfold g
    rw [abs_mul,abs_of_nonneg (pow_nonneg (sub_nonneg.mpr (unitValue x).2.2) _)]
    exact (mul_le_of_le_one_right (abs_nonneg _)
      (pow_le_one₀ (sub_nonneg.mpr (unitValue x).2.2) (sub_le_self _ (unitValue x).2.1))).trans (hC _)
  have h₁ := two_rank_density_integral r r.rev hrs mf hfl
  have h₂ := two_rank_density_integral r r.rev hrs mg hgl
  simp_rw [show ∀ u : Reports (n+2), p.eval (unitRank r u:ℝ)*(unitRank r (mirror u):ℝ)^q
    = f (order r u) (order r.rev u) from fun u => by simp only [unitRank,mirror_order_rev,f]]
  change (∫ u, f (order r u) (order r.rev u) ∂uniformSample (n+2)) =
    densityPower (n-a) a q * (∫ u, g (order r u) (order r.rev u) ∂uniformSample (n+2))
  rw [h₁,h₂]
  have hi :
      (∫ x, (∫ y, f x y*jointPivotDensity n a b x y ∂uniformCoin) ∂uniformCoin) =
        densityPower (n-a) a q *
          (∫ x, (∫ y, g x y*jointPivotDensity n a b x y ∂uniformCoin) ∂uniformCoin) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [coin_interior] with x hx
    have hfx : (∫ y, f x y*jointPivotDensity n a b x y ∂uniformCoin) =
        p.eval x * (∫ y, (1-y)^q*jointPivotDensity n a b x y ∂uniformCoin) := by
      rw [← integral_const_mul]
      apply integral_congr_ae
      filter_upwards [coin_interior] with y hy
      simp only [f,unitValue_eq (Ioo_subset_Icc_self hx),
        unitValue_eq (Ioo_subset_Icc_self (complement_inside hy)),mul_assoc]
    have hgx : (∫ y, g x y*jointPivotDensity n a b x y ∂uniformCoin) =
        (p.eval x*(1-x)^q) * (∫ y, jointPivotDensity n a b x y ∂uniformCoin) := by
      rw [← integral_const_mul]
      simp only [g,unitValue_eq (Ioo_subset_Icc_self hx)]
    rw [hfx,hgx,jointPivotDensity_power hab hbn hx,show n-b=a by omega]
    ring
  change ((n:ℝ)+2)*((n:ℝ)+1)*
      (∫ x, (∫ y, f x y*jointPivotDensity n a b x y ∂uniformCoin) ∂uniformCoin) =
    densityPower (n-a) a q * (((n:ℝ)+2)*((n:ℝ)+1)*
      (∫ x, (∫ y, g x y*jointPivotDensity n a b x y ∂uniformCoin) ∂uniformCoin))
  rw [hi]
  ring

theorem rank_pivot_maximal_correlation {n : ℕ} (r : Fin (n+2)) (hrs : r < r.rev)
    (f g : Lp ℝ 2 (unitRankLaw r)) (hg0 : inner ℝ g (monoLp (unitRankLaw r) 0) = 0) :
    |∫ u, f (unitRank r u)*g (unitRank r (mirror u)) ∂uniformSample (n+2)| ≤
      (((r.val:ℝ)+1)/(((n-r.val:ℕ):ℝ)+2))*‖f‖*‖g‖ := by
  have hR : r.val ≤ n-r.val := by simp [Fin.lt_def,Fin.val_rev] at hrs; omega
  exact maximal_correlation_of_pivot_moments (β := densityPower (n-r.val) r.val) (unitRank_preserving r)
    ((unitRank_preserving r).comp (mirror_law (n+2))) (rank_law_symmetric r)
    (by positivity) (fun j hj => by
      have h := densityPower_bounds (n-r.val) r.val j hR hj
      rw [abs_of_nonneg h.1]
      exact h.2)
    (rank_pivot_power r hrs) f g hg0

end
end V8.RealModel.Ranks
