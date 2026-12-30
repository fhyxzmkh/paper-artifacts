import Paper.CountJitterModel
import Paper.LatticeNormalRisk
import Paper.ScalarRisk.Channel
import Paper.Targets
import Paper.Decision

set_option autoImplicit false

namespace Paper

open MeasureTheory ProbabilityTheory

private theorem signNormalizedCenter_representative {n : ℕ} (hn : 0 < n) (g : ℝ) (r : Fin (n+1)) :
    signNormalizedCenter n (fun i => g*sign (ScalarRisk.representative r i)) =
      Real.sqrt n*g*(2*ScalarRisk.scalarTarget n r-1) := by
  let x : Matrix n 1 := fun i _ => ScalarRisk.representative r i
  have hh : counts x 0 = r := ScalarRisk.bitCount_representative r
  have hcount : countPos x 0 = r.val := congrArg Fin.val hh
  have he := congrArg (fun z : ℤ => (z : ℝ)) (signSums_eq_countPos x 0)
  simp only [signSums,hcount,x] at he
  push_cast at he
  have hterm (i : Fin n) : (if ScalarRisk.representative r i = true then (1 : ℝ) else -1) =
      sign (ScalarRisk.representative r i) := by
    cases ScalarRisk.representative r i <;> norm_num [sign]
  have hsum : ∑ i, sign (ScalarRisk.representative r i) = 2*(r.val : ℝ)-n := by
    simpa only [Int.cast_ite,Int.cast_one,Int.cast_neg,hterm] using he
  rw [signNormalizedCenter_fixed_input, hsum]
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hs : (Real.sqrt (n : ℝ))^2 = n := Real.sq_sqrt hN.le
  unfold ScalarRisk.scalarTarget
  field_simp
  rw [hs]
  ring

private theorem scalarSignedTarget_mem {n : ℕ} (hn : 0 < n) (r : Fin (n+1)) :
    2*ScalarRisk.scalarTarget n r-1 ∈ Set.Icc (-1 : ℝ) 1 := by
  have hN : 0 < (n : ℝ) := by exact_mod_cast hn
  have hr : (r.val : ℝ) ≤ n := by exact_mod_cast (Nat.le_of_lt_succ r.isLt)
  have hu : ScalarRisk.scalarTarget n r ≤ 1 := (div_le_one hN).2 hr
  have hl : 0 ≤ ScalarRisk.scalarTarget n r := by unfold ScalarRisk.scalarTarget; positivity
  exact ⟨by linarith,by linarith⟩

theorem boundedInformation_finite_upper {n T : ℕ} (Q : Channel T)
    (hn : 0 < n) (hT : 0 < T) {g W τ : ℝ} (hg : g ∈ Set.Icc (0 : ℝ) 1)
    (hCal : Calibrated Q (fun _ => g))
    (hτ : ∀ r : Fin (n+1), signCountNormalL1 n (fun i => g*sign (ScalarRisk.representative r i)) ≤ τ)
    (f : ℝ → ℝ) (hf : Measurable f) (hRange : ∀ z, f z ∈ Set.Icc (-1 : ℝ) 1)
    (hLoss : ∀ θ ∈ Set.Icc (-1 : ℝ) 1,
      ∫ z, (f z-θ)^2 ∂gaussianReal (Real.sqrt n*g*θ) 1 ≤ W)
    (mode : DecoderMode) : mode.risk n Q ≤ (W+4*τ)/4 := by
  let _ : Nonempty (Fin T) := ⟨⟨0,hT⟩⟩
  let a := signUncenteredOrigin n
  let d := signLatticeSpacing n
  let fAvg (k : Fin (n+1)) := ∫ z, f z ∂latticeCellNoise a d (k.val : ℤ)
  let e (k : Fin (n+1)) := (fAvg k+1)/2
  let eJoint : JointDecoder n T := coordinateAsJoint (fun _ => e)
  have hrisk : mode.risk n Q ≤ worstLoss Q eJoint := by
    cases mode
    · exact ciInf_le (worstLoss_range_bddBelow _ id) eJoint
    · exact ciInf_le (worstLoss_range_bddBelow _ coordinateAsJoint) (fun _ => e)
  refine hrisk.trans (worstLoss_le _ _ _ ?_)
  intro t x
  change loss Q x t (fun k => e (k t)) ≤ _
  rw [ScalarRisk.column_loss_eq_scalar hCal x t e]
  let r := counts x t
  let θ := 2*ScalarRisk.scalarTarget n r-1
  have hθ := scalarSignedTarget_mem hn r
  have hApprox := hτ r
  rw [signCountNormalL1,signCountJitterDensity_fixed_count,signNormalizedCenter_representative hn] at hApprox
  let P := ScalarRisk.countMass g (ScalarRisk.representative r)
  have hz := lattice_averaged_loss_le_gaussian_loss P (ScalarRisk.countMass_nonneg hg _)
    (fun k => (k.val : ℤ)) a d (signLatticeSpacing_pos hn) (Real.sqrt n*g*θ) f hf hRange
    hθ hApprox
  have hB : ∑ k, P k*(fAvg k-θ)^2 ≤ W+4*τ :=
    hz.trans (add_le_add (hLoss θ hθ) le_rfl)
  change (∑ k, P k*(e k-ScalarRisk.scalarTarget n r)^2) ≤ _
  have he (k : Fin (n+1)) : (e k-ScalarRisk.scalarTarget n r)^2 = (fAvg k-θ)^2/4 := by
    unfold e θ
    ring
  simp_rw [he,← mul_div_assoc,← Finset.sum_div]
  exact div_le_div_of_nonneg_right hB (by norm_num)

end Paper
