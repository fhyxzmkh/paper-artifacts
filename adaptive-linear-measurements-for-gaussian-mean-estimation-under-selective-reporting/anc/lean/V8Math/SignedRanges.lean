import V8Math.SignedBatch
import V8Math.MeanPlan

open Real Set
set_option autoImplicit false
set_option maxHeartbeats 1500000

namespace V8.RealModel
noncomputable section

def signedAdaptiveFactor (lam : ℝ) :=
  let y := min (0.8*lam) 1
  (1-0.1929*y)^2+0.195*y^2/lam+0.0086

theorem signed_adaptiveFactor_early {lam : ℝ} (h : lam ∈ Ioc (0:ℝ) 1.25) :
    signedAdaptiveFactor lam = (1-0.15432*lam)^2+0.1248*lam+0.0086 := by
  have hp : 0 < lam := h.1
  have hu : 0.8*lam ≤ 1 := by linarith [h.2]
  unfold signedAdaptiveFactor
  rw [min_eq_left hu]
  field_simp
  ring

theorem signed_adaptiveFactor_late {lam : ℝ} (h : 1.25 ≤ lam) :
    signedAdaptiveFactor lam = (1-0.1929)^2+0.195/lam+0.0086 := by
  have hp : 1 ≤ 0.8*lam := by linarith
  unfold signedAdaptiveFactor
  rw [min_eq_right hp]
  ring

theorem signed_fixedFactor_antitone {x y : ℝ} (hx : 0 ≤ x) (hxy : x ≤ y) :
    signedFixedFactor y ≤ signedFixedFactor x := by
  have h₁ : 0.03045*x ≤ 0.03045*y := mul_le_mul_of_nonneg_left hxy (by norm_num)
  have h₂ := pow_le_pow_left₀ (by positivity : 0 ≤ (0.03045:ℝ)*x) h₁ 2
  unfold signedFixedFactor
  exact sub_le_sub_left (div_le_div_of_nonneg_right
    (add_le_add h₁ (mul_le_mul_of_nonneg_left h₂ (by norm_num))) (by norm_num)) 1

theorem signed_first_range_gap {lam : ℝ} (h : lam ∈ Icc (0.45:ℝ) 0.95) :
    signedAdaptiveFactor lam < signedFixedFactor (2*lam+6*0.015^2) := by
  obtain ⟨hl,hu⟩ := h
  let G := fun x : ℝ => signedFixedFactor (2*x+6*0.015^2)-((1-0.15432*x)^2+0.1248*x+0.0086)
  have hleft : 0.0005 ≤ G 0.45 := by norm_num [G,signedFixedFactor]
  have hright : 0.0005 ≤ G 0.95 := by norm_num [G,signedFixedFactor]
  have hchord : (0.95-lam)*G 0.45+(lam-0.45)*G 0.95 ≤ 0.5*G lam := by
    apply sub_nonneg.mp
    rw [show 0.5*G lam-((0.95-lam)*G 0.45+(lam-0.45)*G 0.95) =
        (0.5*(0.15432^2+0.52*(2*0.03045)^2/0.4142))*((lam-0.45)*(0.95-lam)) by
      dsimp only [G,signedFixedFactor]
      ring]
    exact mul_nonneg (by norm_num) (mul_nonneg (by linarith) (by linarith))
  have hp : 0 < G lam := by
    linarith only [hchord,mul_le_mul_of_nonneg_left hleft (by linarith : 0 ≤ 0.95-lam),
      mul_le_mul_of_nonneg_left hright (by linarith : 0 ≤ lam-0.45)]
  rw [signed_adaptiveFactor_early ⟨by linarith,by linarith⟩]
  exact sub_pos.mp hp

theorem signed_second_range_gap {lam : ℝ} (h : lam ∈ Icc (1.3:ℝ) 1.5) :
    signedAdaptiveFactor lam < 0.9*signedFixedFactor (lam+2*0.015^2) := by
  obtain ⟨hl,hu⟩ := h
  have hp : 0 < lam := by linarith
  let B := fun x : ℝ => 0.9*signedFixedFactor (x+2*0.015^2)-((1-0.1929)^2+0.0086)
  let G := fun x : ℝ => B x-0.195/x
  have hleft : 0.002 ≤ G 1.3 := by norm_num [G,B,signedFixedFactor]
  have hright : 0.002 ≤ G 1.5 := by norm_num [G,B,signedFixedFactor]
  have hprod := mul_nonneg (by linarith : 0 ≤ lam-1.3) (by linarith : 0 ≤ 1.5-lam)
  have hB : (1.5-lam)*B 1.3+(lam-1.3)*B 1.5 ≤ 0.2*B lam := by
    apply sub_nonneg.mp
    rw [show 0.2*B lam-((1.5-lam)*B 1.3+(lam-1.3)*B 1.5) =
        (0.2*0.9*0.52*0.03045^2/0.4142)*((lam-1.3)*(1.5-lam)) by
      dsimp only [B,signedFixedFactor]
      ring]
    exact mul_nonneg (by norm_num) hprod
  have hU : 0.2*(0.195/lam) ≤ (1.5-lam)*(0.195/1.3)+(lam-1.3)*(0.195/1.5) := by
    rw [← mul_div_assoc,div_le_iff₀ hp]
    nlinarith only [hprod]
  have hchord : (1.5-lam)*G 1.3+(lam-1.3)*G 1.5 ≤ 0.2*G lam := by
    dsimp only [G]
    linarith only [hB,hU]
  have hGl : 0 < G lam := by
    linarith only [hchord,mul_le_mul_of_nonneg_left hleft (by linarith : 0 ≤ 1.5-lam),
      mul_le_mul_of_nonneg_left hright (by linarith : 0 ≤ lam-1.3)]
  rw [signed_adaptiveFactor_late (by linarith)]
  dsimp only [G,B] at hGl
  linarith only [hGl]

theorem signed_first_range_budget_gap {lam ε : ℝ} (hlam : lam ∈ Icc (0.45:ℝ) 0.95)
    (he : ε ∈ Icc (0:ℝ) 0.015) :
    signedAdaptiveFactor lam < signedFixedFactor (2*(lam+3*ε^2)) := by
  have he' := pow_le_pow_left₀ he.1 he.2 2
  exact (signed_first_range_gap hlam).trans_le (signed_fixedFactor_antitone
    (by linarith [sq_nonneg ε,hlam.1]) (by linarith))

theorem signed_second_range_budget_gap {lam ε : ℝ} (hlam : lam ∈ Icc (1.3:ℝ) 1.5)
    (he : ε ∈ Icc (0:ℝ) 0.015) :
    signedAdaptiveFactor lam < 0.9*signedFixedFactor (lam+2*ε^2) := by
  have he' := pow_le_pow_left₀ he.1 he.2 2
  exact (signed_second_range_gap hlam).trans_le (mul_le_mul_of_nonneg_left
    (signed_fixedFactor_antitone (by linarith [sq_nonneg ε,hlam.1]) (by linarith))
    (by norm_num))

theorem signed_example_bounds :
    capSquare 0.015 * signedAdaptiveFactor 0.65205 < 0.00012876 ∧
    0.00012921 < capSquare 0.015 * signedFixedFactor (5800*0.015^2) ∧
    0.00013629 < capSquare 0.015 * signedFixedFactor (2900*0.015^2) ∧
    signedAdaptiveFactor 0.65205 / signedFixedFactor (2900*0.015^2) < 0.945 := by
  have hU := signed_adaptiveFactor_early (lam := 0.65205) (by constructor <;> norm_num)
  have hB₁ : 0 ≤ signedFixedFactor (5800*0.015^2) := by norm_num [signedFixedFactor]
  have hB₂ : 0 < signedFixedFactor (2900*0.015^2) := by norm_num [signedFixedFactor]
  have hc₁ : 0.63661977*0.015^2 ≤ capSquare 0.015 :=
    mul_le_mul_of_nonneg_right biasUnit_bounds.1 (by norm_num)
  have hc₂ : capSquare 0.015 ≤ 0.63662*0.015^2 :=
    mul_le_mul_of_nonneg_right biasUnit_bounds.2.1 (by norm_num)
  refine ⟨?_,?_,?_,?_⟩
  · exact (mul_le_mul_of_nonneg_right hc₂ (by rw [hU];norm_num)).trans_lt (by rw [hU];norm_num)
  · exact (by norm_num [signedFixedFactor] :
      0.00012921 < (0.63661977*0.015^2)*signedFixedFactor (5800*0.015^2)).trans_le
      (mul_le_mul_of_nonneg_right hc₁ hB₁)
  · exact (by norm_num [signedFixedFactor] :
      0.00013629 < (0.63661977*0.015^2)*signedFixedFactor (2900*0.015^2)).trans_le
      (mul_le_mul_of_nonneg_right hc₁ hB₂.le)
  · rw [div_lt_iff₀ hB₂,hU]
    norm_num [signedFixedFactor]

theorem signed_average_numeric :
    capSquare 0.015+(1+0.015)/1000000 < 0.0001443 := by
  unfold capSquare
  linarith only [mul_le_mul_of_nonneg_right biasUnit_bounds.2.1 (by norm_num : 0 ≤ (0.015:ℝ)^2)]

theorem signed_adaptive_budget_domain {N k : ℕ} {ε : ℝ} (he : ε ∈ Ioc (0:ℝ) 0.015)
    (hN : 200 ≤ (N:ℝ)*ε^2) (hk : (k:ℝ)*ε^2 ∈ Icc (0.45:ℝ) 1.5) :
    2000 ≤ k ∧ 4*k ≤ N ∧ 194 ≤ ((N-4*k:ℕ):ℝ)*ε^2 ∧ 2 ≤ N-4*k := by
  have he2 := pow_le_pow_left₀ he.1.le he.2 2
  have hε : 0 < ε^2 := sq_pos_of_pos he.1
  have h2000 : (2000:ℝ) ≤ k := by
    have h := hk.1.trans (mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg _))
    linarith
  have h4r : 4*(k:ℝ) ≤ N := le_of_mul_le_mul_right (by linarith [hk.2]) hε
  have h4 : 4*k ≤ N := by exact_mod_cast h4r
  have hn : (194:ℝ) ≤ ((N-4*k:ℕ):ℝ)*ε^2 := by
    rw [Nat.cast_sub h4,Nat.cast_mul,Nat.cast_ofNat]
    linarith [hk.2]
  have hn2 : (2:ℝ) ≤ ((N-4*k:ℕ):ℝ) := by
    have h := mul_le_mul_of_nonneg_left he2 (Nat.cast_nonneg (N-4*k))
    linarith
  exact ⟨by exact_mod_cast h2000,h4,hn,by exact_mod_cast hn2⟩

theorem signed_example_lower_bounds :
    0.00012921 < cappedBatchMinimax 1000000 5800 1 0.015 ∧
    0.00013629 < cappedBatchMinimax 1000000 2900 1 0.015 := by
  constructor
  · exact signed_example_bounds.2.1.trans
      (signed_capped_batch_fixed_strict (by norm_num) (by norm_num) (by norm_num) (by norm_num))
  · exact signed_example_bounds.2.2.1.trans
      (signed_capped_batch_fixed_strict (by norm_num) (by norm_num) (by norm_num) (by norm_num))

theorem signed_example_average :
    cappedBatchMinimax 1000000 1 1 0.015 < 0.0001443 := by
  rw [capped_batch_fixed]
  exact (sumPlan_bound (by norm_num) (by norm_num) (by norm_num)).trans_lt signed_average_numeric

end
end V8.RealModel


