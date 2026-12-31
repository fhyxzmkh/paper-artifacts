import V8Math.GroupExpansion
import V8Math.MomentTable

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a ε z : ℝ}

theorem edge_last_rms (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms planeG (edgeLast a ε) ≤ ε*(2*rms standardG (pairA a)*rms standardG (pairE a ε)
      + rms standardG (pairD a ε)^2) := by
  have h1 := ((factor_A a).outer (factor_E ha he)).lp
  have h2 := ((factor_E ha he).outer (factor_A a)).lp
  have h3 := ((factor_D ha he).outer (factor_D ha he)).lp
  have h12 : MemLp (fun p => pairOuter (pairA a) (pairE a ε) p +
      pairOuter (pairE a ε) (pairA a) p) 2 planeG := h1.add h2
  unfold edgeLast
  rw [rms_scale,abs_of_nonneg he.1]
  apply mul_le_mul_of_nonneg_left _ he.1
  apply ((rms_add h12 h3).trans (add_le_add (rms_add h1 h2) le_rfl)).trans
  simp only [pairOuter_rms]
  exact le_of_eq (by ring)

theorem groupPairs_rms (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms groupG (groupPairs a ε) = √3 * rms planeG (edgeLast a ε) := by
  rw [groupPairs,rms,(edge_last ha he).cycleEnergy,Real.sqrt_mul (by norm_num)]
  rfl

theorem groupTriple_rms (a ε : ℝ) :
    rms groupG (groupTriple a ε) = rms standardG (pairF a ε)^3 := by
  rw [groupTriple,tripleOuter_rms]
  ring

theorem groupRest_rms (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms groupG (groupRest a ε) ≤
      rms groupG (groupLead a ε)+√3*rms planeG (edgeLast a ε)+rms standardG (pairF a ε)^3 := by
  have hf := factor_F ha he
  have h1 : MemLp (groupLead a ε) 2 groupG := (edge_third ha he).cycleLp
  have h2 : MemLp (groupPairs a ε) 2 groupG := (edge_last ha he).cycleLp
  have h3 : MemLp (groupTriple a ε) 2 groupG := tripleOuter_lp hf hf hf
  have h12 : MemLp (fun p => groupLead a ε p+groupPairs a ε p) 2 groupG := h1.add h2
  rw [← groupPairs_rms ha he,← groupTriple_rms]
  exact (rms_add h12 h3).trans (add_le_add (rms_add h1 h2) le_rfl)

theorem pairD_rms (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms standardG (pairD a ε) ≤ rms standardG (pairB a)+ε*rms standardG (pairE a ε) := by
  have h := rms_add (factor_B a).lp ((factor_E ha he).lp.const_mul ε)
  rw [rms_scale,abs_of_nonneg he.1] at h
  exact h

theorem pairF_rms (ha : |a| ≤ 3) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms standardG (pairF a ε) ≤ rms standardG (pairA a)+ε*rms standardG (pairD a ε) := by
  have h := rms_add (factor_A a).lp ((factor_D ha he).lp.const_mul ε)
  rw [rms_scale,abs_of_nonneg he.1] at h
  exact h

theorem pairC_near (hz : |z-1| ≤ 1.65) : |pairC*z| ≤ 3 := by
  have h : |z| ≤ 2.65 := abs_le.mpr ⟨by linarith [(abs_le.mp hz).1],by linarith [(abs_le.mp hz).2]⟩
  rw [abs_mul,abs_of_nonneg (le_trans (by norm_num) pairC_range.1)]
  exact (mul_le_mul pairC_range.2 h (abs_nonneg _) (by norm_num)).trans (by norm_num)

theorem pairA_max (hz : |z-1| ≤ 1.65) : rms standardG (pairA (pairC*z)) ≤ 1.88 := by
  rw [rms,pairX_eq,Real.sqrt_le_iff]
  exact ⟨by norm_num, ((le_abs_self _).trans (table_sup_X hz)).trans (by norm_num)⟩

theorem pairB_max (hz : |z-1| ≤ 1.65) : rms standardG (pairB (pairC*z)) ≤ 2.85 := by
  rw [rms,pairY_eq,Real.sqrt_le_iff]
  exact ⟨by norm_num, ((le_abs_self _).trans (table_sup_Y hz)).trans (by norm_num)⟩

theorem pairE_max (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms standardG (pairE (pairC*z) ε) ≤ 6.4 := by
  have hh := pairE_second_bound (pairC_near hz) he
  have hj := (le_abs_self _).trans (table_sup_J hz)
  exact le_of_sq_le_sq (by linarith only [hh,hj]) (by norm_num)

theorem pairD_max (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms standardG (pairD (pairC*z) ε) ≤ 2.914 := by
  apply (pairD_rms (pairC_near hz) he).trans
  exact (add_le_add (pairB_max hz) (mul_le_mul he.2 (pairE_max hz he)
    (rms_nonneg _ _) (by norm_num))).trans (by norm_num)

theorem pairF_max (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms standardG (pairF (pairC*z) ε) ≤ 1.88+0.02914 := by
  apply (pairF_rms (pairC_near hz) he).trans
  exact (add_le_add (pairA_max hz) (mul_le_mul he.2 (pairD_max hz he)
    (rms_nonneg _ _) (by norm_num))).trans (by norm_num)

end
end V8.RealModel
