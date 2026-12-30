import Paper.Intro
import Paper.AverageMask
import Paper.FiniteCounterexample
import Paper.Covariance
import Paper.DirectInversion

set_option autoImplicit false
set_option maxHeartbeats 1600000
noncomputable section
namespace Preprint.Two
open Paper
open Paper.FiniteCounterexample (pair pair_eta sum_pair)

variable {R : ℝ}

def g (R : ℝ) := (R-1)/(R+3)
def rr (h : 1 < R) : Channel 2 where
  weight x y := (if x = y then R else 1) / (R+3)
  nonneg x y := by
    have : 0 < R := by linarith
    split <;> positivity
  mass x := by
    have ht (y : Row 2) :
        (if x = y then R else 1) = 1 + (if x = y then R-1 else 0) := by
      split <;> ring
    simp only [ht, ← Finset.sum_div, Finset.sum_add_distrib]
    simp
    field_simp
    ring

theorem pure (h : 1 < R) : PureLDP (rr h) (Real.log R) := by
  have hr : 0 < R := by linarith
  intro x x' y
  simp only [rr, Real.exp_log hr, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  split_ifs <;> nlinarith

theorem calibration (h : 1 < R) : Calibrated (rr h) (fun _ => g R) := by
  have hr : 0 < R := by linarith
  intro t
  refine ⟨div_pos (by linarith) (by linarith),?_⟩
  intro x
  have step (y : Row 2) :
      (rr h).weight x y * sign (y t) =
        (sign (y t) + (if x = y then (R-1)*sign (y t) else 0)) / (R+3) := by
    simp only [rr]
    split <;> ring
  have fair : (∑ y : Row 2, sign (y t)) = 0 := by
    rw [sum_pair]
    fin_cases t <;> norm_num [Fintype.sum_bool,sign]
  simp only [step, ← Finset.sum_div, Finset.sum_add_distrib, fair, zero_add,
    Finset.sum_ite_eq, Finset.mem_univ, ite_true, g]
  ring

theorem optimalGain (h : 1 < R) (Q : Channel 2) (μ : Fin 2 → ℝ)
    (hp : PureLDP Q (Real.log R)) (hc : Calibrated Q μ) :
    min (μ 0) (μ 1) ≤ g R := by
  let q := averagedMask Q
  have hr : 0 < R := by linarith
  have a := averagedMask_gain Q μ hc 0
  have b := averagedMask_gain Q μ hc 1
  have m := q.mass
  change q.gain 0 = μ 0 at a
  change q.gain 1 = μ 1 at b
  unfold MaskLaw.gain at a b
  rw [sum_pair] at a b m
  norm_num [Fintype.sum_bool, sign] at a b m
  have l (u : Row 2) : q.weight (pair true true) ≤ R * q.weight u := by
    simpa only [Real.exp_log hr] using averagedMask_weight_ratio Q (Real.log R) hp (pair true true) u
  have eq : (μ 0 + μ 1)/2 = q.weight (pair true true)-q.weight (pair false false) := by
    linarith only [a,b]
  have hi : (R+3) * q.weight (pair true true) ≤ R := by
    linarith only [congrArg (fun z => R*z) m,l (pair true false),l (pair false true),l (pair false false)]
  have bound : (μ 0 + μ 1)/2 ≤ g R := by
    rw [eq, g, le_div_iff₀ (by linarith : 0 < R+3)]
    apply le_of_mul_le_mul_left _ hr
    linarith only [mul_le_mul_of_nonneg_left hi (sub_nonneg.mpr h.le),
      mul_le_mul_of_nonneg_left (l (pair false false)) (show 0 ≤ R+3 by linarith)]
  linarith only [min_le_left (μ 0) (μ 1),min_le_right (μ 0) (μ 1),bound]

def direct (n : ℕ) (μ : Fin 2 → ℝ) : JointDecoder n 2 :=
  fun t k => ScalarRisk.invertGain n (μ t) (k t)

theorem optimalInversion (h : 1 < R) {n : ℕ} (hn : 0 < n)
    (Q : Channel 2) (μ : Fin 2 → ℝ) (hp : PureLDP Q (Real.log R)) (hc : Calibrated Q μ) :
    worstLoss (rr h) (direct n (fun _ => g R)) ≤ worstLoss Q (direct n μ) := by
  have hg := ((calibration h) 0).1
  change 0 < g R at hg
  have hr := invertGain_worstLoss_uniform (rr h) hn hg.ne' (calibration h)
  change worstLoss (rr h) (direct n (fun _ => g R)) = _ at hr
  rw [hr]
  have col (t : Fin 2) : (⨆ x : Matrix n 2, loss Q x t (direct n μ t)) =
      (1 - (μ t)^2)/(4*(n:ℝ)*(μ t)^2) := by
    have H (x : Matrix n 2) : loss Q x t (direct n μ t) =
        (1 - (μ t)^2)/(4*(n:ℝ)*(μ t)^2) :=
      (ScalarRisk.column_loss_eq_scalar hc x t _).trans
        (ScalarRisk.invertGain_squaredError hn (hc t).1.ne' (counts x t))
    simp only [H,ciSup_const]
  obtain ⟨t,ht⟩ : ∃ t, μ t ≤ g R := by
    rcases min_le_iff.mp (optimalGain h Q μ hp hc) with a|b
    · exact ⟨0,a⟩
    · exact ⟨1,b⟩
  unfold worstLoss
  simp only [col]
  refine le_trans ?_ (le_ciSup (f := fun t => (1-(μ t)^2)/(4*(n:ℝ)*(μ t)^2))
    (Set.finite_range _).bddAbove t)
  have ht' := (hc t).1
  have hn' : 0 < (n : ℝ) := by exact_mod_cast hn
  apply (div_le_div_iff₀ (by positivity) (by positivity)).mpr
  nlinarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ ht'.le ht 2) hn'.le]

/-- Integer coefficients count the 16 possible pairs of reports, grouped by
    released counts and by the number of truthful rows. -/
def bucket (x : Matrix 2 2) (k : Counts 2 2) (a b : Bool) : ℤ :=
  ∑ y : Matrix 2 2, if counts y = k ∧ decide (x 0 = y 0) = a ∧
    decide (x 1 = y 1) = b then 1 else 0

def A := exampleInput true
def B := exampleInput false

def delta (k : Counts 2 2) : ℤ :=
  bucket B k false false - bucket A k false false

private theorem factors :
    ∀ k : Counts 2 2, bucket A k true true = bucket B k true true ∧
       bucket A k true false + bucket A k false true =
       bucket B k true false + bucket B k false true + delta k := by
  decide +kernel

private theorem total : (∑ k, |delta k|) = 4 := by decide +kernel

theorem mass (h : 1 < R) (x : Matrix 2 2) (k : Counts 2 2) :
    releaseMass (rr h) x k =
      ((bucket x k true true : ℝ)*R^2 +
      ((bucket x k true false : ℝ)+(bucket x k false true : ℝ))*R +
      (bucket x k false false : ℝ))/(R+3)^2 := by
  unfold releaseMass bucket
  push_cast
  simp only [Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_div]
  apply Finset.sum_congr rfl
  intro y _
  by_cases c : counts y = k
  · by_cases a : x 0 = y 0 <;> by_cases b : x 1 = y 1 <;>
      simp [c,outputWeight,Fin.prod_univ_two,rr,a,b]
    ring
  · simp [c]

theorem gap (h : 1 < R) (k : Counts 2 2) :
    releaseMass (rr h) A k - releaseMass (rr h) B k =
    (delta k : ℝ) * ((R - 1)/(R+3)^2) := by
  have f : (bucket A k true false : ℝ) + bucket A k false true =
      (bucket B k true false : ℝ) + bucket B k false true + (delta k : ℝ) := by exact_mod_cast (factors k).2
  rw [mass,mass, (factors k).1, f, ← sub_div, ← mul_div_assoc]
  congr 1
  unfold delta
  push_cast
  ring

theorem exactTV (h : 1 < R) : TV (releaseMass (rr h) A) (releaseMass (rr h) B) =
    2*(R-1)/(R+3)^2 := by
  have hr : 0 < R := by linarith
  have H : (∑ k, |(delta k : ℝ)|) = 4 := by exact_mod_cast total
  simp only [TV, gap,abs_mul,abs_of_pos (div_pos (sub_pos.mpr h) (by positivity : 0 < (R+3)^2)),
    ← Finset.sum_mul,H]
  ring

theorem headline :
    let q := rr (by norm_num : (1:ℝ)<4)
    let p := releaseMass q A
    let r := releaseMass q B
    PureLDP q (Real.log 4) ∧ Calibrated q (fun _ => 3/7) ∧ counts A = counts B ∧
    TV p r = 6/49 ∧ 6/49 ≤ D q 2 ∧
    (∀ a, (∀ z, a z ∈ Set.Icc (0:ℝ) 1) → equalPriorAccuracy p r a ≤ 55/98) ∧
    (∃ a : Counts 2 2 → Bool, equalPriorAccuracy p r (fun z => if a z then 1 else 0) = 55/98) ∧
    (56.115:ℝ) < 100*(55/98) ∧ 100*(55/98:ℝ) < 56.125 := by
  intro q p r
  have hc : counts A = counts B := exampleInput_sameCounts
  have ht : TV p r = 6/49 := (exactTV (by norm_num : (1:ℝ)<4)).trans (by norm_num)
  have hcal : Calibrated q (fun _ => 3/7) := by
    have H := calibration (by norm_num : (1:ℝ)<4)
    norm_num [g] at H
    exact H
  refine ⟨pure _,hcal,hc,ht,ht.symm.le.trans ((D_le_iff q 2 _).mp le_rfl A B hc),?_,?_,by norm_num,by norm_num⟩
  · intro a ha
    exact (equalPriorAccuracy_le p r a (releaseMass_sum q A) (releaseMass_sum q B) ha).trans
      (by rw [ht]; norm_num)
  · obtain ⟨a,ha⟩ := exists_optimal_deterministic_test p r (releaseMass_sum q A) (releaseMass_sum q B)
    exact ⟨a,ha.trans (by rw [ht]; norm_num)⟩

end Preprint.Two
