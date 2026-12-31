import V8Math.GroupRms

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

variable {a ε z : ℝ}

theorem pairX_square (a : ℝ) : pairX a = rms standardG (pairA a)^2 := by
  rw [rms_sq,pairX_eq]

theorem pairY_square (a : ℝ) : pairY a = rms standardG (pairB a)^2 := by
  rw [rms_sq,pairY_eq]

theorem groupLead_max (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms groupG (groupLead (pairC*z) ε) ≤ 17.18 := by
  apply le_of_sq_le_sq _ (by norm_num)
  rw [rms_sq,groupLead_energy (pairC_near hz) he,pairX_square,pairY_square]
  have h1 := pow_le_pow_left₀ (rms_nonneg _ _) (pairE_max hz he) 2
  have h2 := pow_le_pow_left₀ (mul_nonneg (rms_nonneg _ _) (rms_nonneg _ _))
    (mul_le_mul (pairA_max hz) (pairB_max hz) (rms_nonneg _ _) (by norm_num)) 2
  linarith only [h1,h2]

theorem edge_last_max (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms planeG (edgeLast (pairC*z) ε) ≤ 0.01*(2*1.88*6.4+2.914^2) := by
  apply (edge_last_rms (pairC_near hz) he).trans
  have hp := rms_nonneg standardG (pairA (pairC*z))
  have hq := rms_nonneg standardG (pairE (pairC*z) ε)
  exact mul_le_mul he.2 (add_le_add
    (mul_le_mul (mul_le_mul_of_nonneg_left (pairA_max hz) (by norm_num))
      (pairE_max hz he) hq (by norm_num))
    (pow_le_pow_left₀ (rms_nonneg _ _) (pairD_max hz he) 2)) (by positivity) (by norm_num)

theorem groupRest_max (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms groupG (groupRest (pairC*z) ε) < 25 := by
  have hs : √(3:ℝ) ≤ 1.733 := Real.sqrt_le_iff.mpr ⟨by norm_num,by norm_num⟩
  have hp := mul_le_mul hs (edge_last_max hz he) (rms_nonneg _ _) (by norm_num)
  have ht := pow_le_pow_left₀ (rms_nonneg _ _) (pairF_max hz he) 3
  exact lt_of_le_of_lt ((groupRest_rms (pairC_near hz) he).trans
    (add_le_add (add_le_add (groupLead_max hz he) hp) ht)) (by norm_num)

theorem groupTriple_split (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms standardG (pairF (pairC*z) ε)^3 ≤
      rms standardG (pairA (pairC*z))^3 +
      (3*0.01*(1.88+0.02914)^2)*rms standardG (pairD (pairC*z) ε) := by
  let F := rms standardG (pairF (pairC*z) ε)
  let A := rms standardG (pairA (pairC*z))
  let D := rms standardG (pairD (pairC*z) ε)
  have hf : 0 ≤ F := rms_nonneg _ _
  have ha : 0 ≤ A := rms_nonneg _ _
  have hd : 0 ≤ D := rms_nonneg _ _
  have hu : F ≤ 1.88+0.02914 := pairF_max hz he
  have hv : A ≤ 1.88+0.02914 := (pairA_max hz).trans (by norm_num)
  have hsub : F-A ≤ 0.01*D :=
    sub_le_iff_le_add'.mpr ((pairF_rms (pairC_near hz) he).trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right he.2 hd)))
  have hs : F^2+F*A+A^2 ≤ 3*(1.88+0.02914)^2 := by
    linarith only [pow_le_pow_left₀ hf hu 2,pow_le_pow_left₀ ha hv 2,
      mul_le_mul hu hv ha (by norm_num)]
  change F^3 ≤ A^3+_*D
  linarith only [mul_le_mul hsub hs (by positivity) (by positivity)]

theorem edge_last_split (hz : |z-1| ≤ 1.65) (he : ε ∈ Icc (0:ℝ) 0.01) :
    rms planeG (edgeLast (pairC*z) ε) ≤
      0.01*(2*1.88*rms standardG (pairE (pairC*z) ε)+2.914*rms standardG (pairD (pairC*z) ε)) := by
  apply (edge_last_rms (pairC_near hz) he).trans
  have h1 := rms_nonneg standardG (pairA (pairC*z))
  have h2 := rms_nonneg standardG (pairE (pairC*z) ε)
  apply mul_le_mul he.2 _ (by positivity) (by norm_num)
  rw [sq]
  exact add_le_add
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (pairA_max hz) (by norm_num)) h2)
    (mul_le_mul_of_nonneg_right (pairD_max hz he) (rms_nonneg _ _))

end
end V8.RealModel
