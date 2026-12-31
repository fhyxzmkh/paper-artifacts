import V8Math.TreeBlockConcrete

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 550000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

attribute [local instance] Classical.propDecidable

variable (c : TreeSearchParameters)

theorem blockMoment_at_tail {μ ε pilot v : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (hμ : μ ∈ Icc (-1:ℝ) 1) (he : ε ∈ Ioc (0:ℝ) (1/2))
    (ht : 128 ≤ c.t) (hD : 16384 ≤ c.divisor)
    (hPilot : |pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t))
    (hv : Search.treeBaseTail c.t ≤ v) {m : ℕ} (hm : m = 2 ∨ m = 4)
    {A : Set ℝ} (hA : A = Ioi v ∨ A = Iio (-v)) :
    let F := fun z : Reports c.blockSize × Reports c.blockCoinCount =>
      Search.blockCountError c.blockPath (c.blockProb pilot) A z.1 z.2
    let p := P.real A
    Integrable (fun z => (F z)^m) ((copies P c.blockSize).prod (uniformSample c.blockCoinCount)) ∧
      (∫ z, (F z)^m ∂(copies P c.blockSize).prod (uniformSample c.blockCoinCount)) ≤
        (c.blockSize:ℝ)*p*((∑ j : Fin c.depth, c.blockLevelPenalty j*c.blockLevelHazard j)+(c.blockSize:ℝ)^13*p) := by
  let _ := hp.1
  intro F p
  have mAh : MeasurableSet A := hA.elim (fun h => h ▸ measurableSet_Ioi) (fun h => h ▸ measurableSet_Iio)
  have hAh (x : ℝ) (hx : x ∈ A) : Search.treeBaseTail c.t ≤ |x| := by
    rcases hA with rfl|rfl
    · exact hv.trans ((show v < x from hx).le.trans (le_abs_self x))
    · have hh : v ≤ -x := by change x < -v at hx; linarith only [hx]
      exact hv.trans (hh.trans (neg_le_abs x))
  have hb0 : 0 < c.blockSize := pow_pos (by decide) _
  have ht1 : 1 ≤ c.t := by linarith
  let fail : Fin c.blockSize → Fin c.depth → Set (Reports c.blockSize) :=
    fun i j => c.blockFailed pilot j (c.blockAncestor j i)
  have hFj : ∀ i j, MeasurableSet (fail i j) := fun _ _ => c.blockFailed_meas _ _ _
  have hFjProb : ∀ i j, (copies P c.blockSize).real (((fun y : Reports c.blockSize => y i) ⁻¹' A) ∩ fail i j) ≤
      p*c.blockLevelHazard j := fun i j => c.blockFailed_hit_mass hp hμ he ht hD hPilot mAh hAh i j
  have hMom :
      ∀ y : Reports c.blockSize, ∀ i, y i ∈ A →
        (∫ u, (Search.visitWeight (c.blockPath i) (c.blockProb pilot y) u-1)^m ∂uniformSample c.blockCoinCount) ≤
          ∑ j, if y ∈ fail i j then c.blockLevelPenalty j else 0 :=
    fun y i _ => c.blockLeaf_moment_bound hm pilot ht1 hD y i
  have h := Search.blockCountError_global_moment hb0 hm c.blockPath (c.blockProb_meas pilot)
    (c.blockProb_mem pilot) (c.blockPath_inverse_bound ht1 hD pilot) mAh hFj
    (penalty := fun j => c.blockLevelPenalty j) (hazard := fun j => c.blockLevelHazard j)
    (fun j => by unfold blockLevelPenalty; positivity) hFjProb hMom
  refine ⟨h.1,h.2.trans_eq ?_⟩
  change (c.blockSize:ℝ)*p*(∑ j : Fin c.depth, c.blockLevelPenalty j*c.blockLevelHazard j)+
    (c.blockSize:ℝ)^12*((c.blockSize:ℝ)^2*p^2) = _
  ring

theorem blockMoment_uniform_small {ζ : ℝ} (hζ : 0 < ζ) :
    ∃ D₀ T : ℝ, 16384 ≤ D₀ ∧ 128 ≤ T ∧
      ∀ c : TreeSearchParameters, D₀ ≤ c.divisor → T ≤ c.t →
      ∀ {μ ε pilot v : ℝ} {P : Measure ℝ},
      InBand μ ε P → μ ∈ Icc (-1:ℝ) 1 → ε ∈ Ioc (0:ℝ) (1/2) →
      |pilot-(∫ x, x ∂P)| ≤ 1/(16*c.t) → Search.treeBaseTail c.t ≤ v →
      ∀ {m : ℕ}, m = 2 ∨ m = 4 →
      ∀ {A : Set ℝ}, A = Ioi v ∨ A = Iio (-v) →
      (∫ z : Reports c.blockSize × Reports c.blockCoinCount,
        (Search.blockCountError c.blockPath (c.blockProb pilot) A z.1 z.2)^m
        ∂(copies P c.blockSize).prod (uniformSample c.blockCoinCount)) ≤
        ζ*((c.blockSize:ℝ)*P.real A) := by
  obtain ⟨D₀,hD₀,hD⟩ := Search.tree_error_sum_uniform (show 0 < ζ/8 by positivity)
  let C : ℝ := (3/2)*(Nat.factorial 15:ℝ)*8^15
  let T := max 128 (2*C/ζ)
  refine ⟨D₀,T,hD₀,le_max_left _ _,?_⟩
  intro c hDc hTc μ ε pilot v P hp hμ he hPilot hv m hm A hA
  have ht : 128 ≤ c.t := (le_max_left _ _).trans hTc
  have ht1 : 1 ≤ c.t := by linarith
  have ht0 : 0 < c.t := by linarith
  have hD₁ := hD₀.trans hDc
  have hmom := (c.blockMoment_at_tail hp hμ he ht hD₁ hPilot hv hm hA).2
  apply hmom.trans
  have hsum := hD c.divisor hDc ht1 c.feedback c.depth
  have hfilter : (Finset.range c.depth).filter (fun j =>
      treePowerAt c.t gamma c.blockPower j ≠ 0) = Finset.range c.depth :=
    Finset.filter_eq_self.mpr fun j hj => c.depth_min j (Finset.mem_range.mp hj)
  have hcost : (∑ j : Fin c.depth, c.blockLevelPenalty j*c.blockLevelHazard j) ≤ ζ/2 := by
    rw [← Finset.sum_range (fun j => c.blockLevelPenalty j*c.blockLevelHazard j)]
    simp only [blockLevelPenalty,blockLevelHazard]
    have hh (j : ℕ) : (2*(treeLevelNodes c.t gamma c.blockPower (j+1):ℝ)^6)*
        (2*exp (-(1/256)*treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j))) =
        4*((treeLevelNodes c.t gamma c.blockPower (j+1):ℝ)^6*
          exp (-(1/256)*treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j))) := by ring
    simp_rw [hh,← Finset.mul_sum]
    have hsum' :
        (∑ j ∈ Finset.range c.depth, (treeLevelNodes c.t gamma c.blockPower (j+1):ℝ)^6*
          exp (-(1/256)*treeNodeScale c.t (treePowerAt c.t gamma c.blockPower j))) ≤ ζ/8 := by
      simpa only [hfilter] using hsum
    linarith only [mul_le_mul_of_nonneg_left hsum' (by norm_num : (0:ℝ) ≤ 4)]
  have hrare := Search.rare_hit_polynomial (⟨he.1.le,he.2⟩ : ε ∈ Icc (0:ℝ) (1/2))
    hμ hp ht hv (c.blockSize_le ht1 (by linarith))
  have hrare' : (c.blockSize:ℝ)^13*P.real A ≤ ζ/2 := by
    have hx : (c.blockSize:ℝ)^13*P.real A ≤ C/c.t^4 := by
      rcases hA with rfl|rfl
      · exact hrare.1
      · exact hrare.2
    have htmp : 2*C/ζ ≤ c.t := (le_max_right _ _).trans hTc
    have hpow : c.t ≤ c.t^4 := by
      simpa only [pow_one] using pow_le_pow_right₀ ht1 (show (1:ℕ) ≤ 4 by decide)
    have htmp' : 2*C ≤ c.t^4*ζ := (div_le_iff₀ hζ).mp (htmp.trans hpow)
    refine hx.trans ((div_le_div_iff₀ (pow_pos ht0 _) (by norm_num : (0:ℝ) < 2)).mpr ?_)
    simpa only [mul_comm] using htmp'
  have hb : 0 ≤ (c.blockSize:ℝ)*P.real A := mul_nonneg (Nat.cast_nonneg _) measureReal_nonneg
  have hh := add_le_add hcost hrare'
  nlinarith only [mul_le_mul_of_nonneg_left hh hb]

end TreeSearchParameters
end
end V8.RealModel

