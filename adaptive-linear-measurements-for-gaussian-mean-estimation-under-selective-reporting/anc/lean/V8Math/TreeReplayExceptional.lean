import V8Math.TreeReplayAbortLaw
import V8Math.TreeShortage

open MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 300000

namespace V8.RealModel
noncomputable section
namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem blockSize_sq_le_searchCount {ε : ℝ} (z : Ranks.Zone c.searchCount ε c.t)
    (hD : 1 ≤ c.divisor) : c.blockSize*c.blockSize ≤ c.searchCount := by
  have hb : (c.blockSize:ℝ) ≤ c.t^2 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using treeInitialPower_size_le c.feedback
      (by linarith [z.big]) hD
  have h := ((pow_le_pow_left₀ (Nat.cast_nonneg c.blockSize) hb 2).trans_eq
    (show (c.t^2)^2 = c.t^4 by ring)).trans z.sample_fourth_le
  rw [pow_two] at h
  exact_mod_cast h

theorem blocks_pos_zone {ε : ℝ} (z : Ranks.Zone c.searchCount ε c.t)
    (hD : 1 ≤ c.divisor) : 0 < c.blocks := by
  have hb : 0 < c.blockSize := by unfold blockSize; positivity
  have hb' : c.blockSize ≤ c.blockSize*c.blockSize := by
    have h : c.blockSize*1 ≤ c.blockSize*c.blockSize := Nat.mul_le_mul_left c.blockSize hb
    rwa [Nat.mul_one] at h
  exact Nat.div_pos (hb'.trans (c.blockSize_sq_le_searchCount z hD)) hb

theorem cost_overflow_ratio (hB : 0 < c.blocks) :
    (4*(c.blockSize:ℝ)^2)/(9*c.blocks) ≤ (8/9)*((c.blockSize:ℝ)^3/c.searchCount) := by
  have hb : 0 < c.blockSize := by unfold blockSize; positivity
  have hn : 0 < c.searchCount := (Nat.div_pos_iff.mp hB).2.trans_lt' hb
  have hbb : c.blockSize ≤ c.blockSize*c.blocks := by
    have h : c.blockSize*1 ≤ c.blockSize*c.blocks := Nat.mul_le_mul_left c.blockSize hB
    rwa [Nat.mul_one] at h
  have hnat : c.searchCount ≤ 2*(c.blockSize*c.blocks) := by
    calc
      _ = c.remainder+c.blockSize*c.blocks := (Nat.mod_add_div _ _).symm
      _ ≤ c.blockSize+c.blockSize*c.blocks := Nat.add_le_add_right (Nat.mod_lt _ hb).le _
      _ ≤ c.blockSize*c.blocks+c.blockSize*c.blocks :=
        Nat.add_le_add_right hbb _
      _ = _ := by omega
  have hnR : (c.searchCount:ℝ) ≤ 2*((c.blockSize:ℝ)*c.blocks) := by exact_mod_cast hnat
  have hB0 : (0:ℝ) < c.blocks := by exact_mod_cast hB
  have hn0 : (0:ℝ) < c.searchCount := by exact_mod_cast hn
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) hn0]
  nlinarith only [mul_le_mul_of_nonneg_left hnR (show (0:ℝ) ≤ 4*(c.blockSize:ℝ)^2 by positivity)]

end TreeSearchParameters

namespace Ranks.Zone

variable {n : ℕ} {ε t : ℝ} (z : Zone n ε t)
include z

theorem pilot_exponential_remainder :
    2*Real.exp (-(n:ℝ)/(2304*t^4)) ≤ (3538944:ℝ)*radius ε^2/t^7 := by
  let u := (n:ℝ)/(2304*t^4)
  have hu : 0 < u := div_pos z.np (by positivity [z.tp])
  have he : Real.exp (-u) ≤ 1/u := by
    rw [Real.exp_neg,← one_div]
    exact one_div_le_one_div_of_le hu (by linarith only [Real.add_one_le_exp u])
  have he' : Real.exp (-(n:ℝ)/(2304*t^4)) ≤ 1/u := by simpa only [u,neg_div] using he
  calc
    _ ≤ 2*(1/u) := mul_le_mul_of_nonneg_left he' (by norm_num)
    _ = 4608*t^4/n := by dsimp [u]; field_simp; ring
    _ ≤ 3538944*radius ε^2/t^7 := by
      apply (div_le_div_iff₀ z.np (pow_pos z.tp 7)).mpr
      calc
        4608*t^4*t^7 = 4608*t^11 := by ring
        _ ≤ 4608*(768*n*radius ε^2) := mul_le_mul_of_nonneg_left z.sample_radius_scale (by norm_num)
        _ = 3538944*radius ε^2*n := by ring

theorem shortage_exponential_remainder :
    Real.exp (-(ranks t ε:ℝ)/10) ≤ 12000*radius ε^2/t^6 := by
  let k : ℝ := ranks t ε
  let A := radius ε
  have hk : 0 < k := by
    dsimp [k]
    exact_mod_cast z.cut.kp
  have hA : 0 < A := z.ap
  have hkt : t^2 ≤ 2*A^2*k :=
    (div_le_iff₀ (by positivity : 0 < 2*A^2)).mp
      (show t^2/(2*A^2) ≤ k from Nat.le_ceil _) |>.trans_eq (by ring)
  have ht6 : t^6 ≤ 2*A^2*k^3 := by
    calc
      t^6 = t^2*(t^2)^2 := by ring
      _ ≤ (2*A^2*k)*k^2 := mul_le_mul hkt
        (pow_le_pow_left₀ (sq_nonneg t) z.k_low 2) (by positivity) (by positivity)
      _ = _ := by ring
  have he := Real.pow_div_factorial_le_exp (k/10) (by positivity) 3
  have he' : k^3 ≤ 6000*Real.exp (k/10) := by norm_num [Nat.factorial] at he; linarith only [he]
  change Real.exp (-k/10) ≤ 12000*A^2/t^6
  calc
    _ = 1/Real.exp (k/10) := by rw [neg_div,Real.exp_neg,one_div]
    _ ≤ 6000/k^3 := by
      rw [div_le_div_iff₀ (Real.exp_pos _) (by positivity),one_mul]
      exact he'
    _ ≤ _ := by
      rw [div_le_div_iff₀ (pow_pos hk 3) (pow_pos z.tp 6)]
      linarith only [mul_le_mul_of_nonneg_left ht6 (show (0:ℝ) ≤ 6000 by norm_num)]

end Ranks.Zone

namespace Search

theorem iid_hit_shortage {n k : ℕ} {P : Measure ℝ} [IsProbabilityMeasure P] (l : ℝ)
    {f : ℝ → ℝ} (mf : Measurable f)
    (hmean : 2*(k:ℝ) ≤ (n:ℝ)*P.real (f ⁻¹' Ioi l)) :
    (copies P n).real {y | Ranks.upperCount (fun i => f (y i)) l < k} ≤ Real.exp (-(k:ℝ)/10) := by
  let Y := fun i (y : Reports n) => f (y i)
  have mY (i : Fin n) : Measurable (Y i) := mf.comp (measurable_pi_apply i)
  have hi : iIndepFun Y (copies P n) := iIndepFun_pi (X := fun _ => f) (fun _ => mf.aemeasurable)
  have hp (i : Fin n) : prob (copies P n) Y l i = P.real (f ⁻¹' Ioi l) := by
    let S := f ⁻¹' Ioi l
    have ms : MeasurableSet S := mf measurableSet_Ioi
    change (copies P n).real ((fun y : Reports n => y i) ⁻¹' S) = P.real S
    simp only [Measure.real_def]
    rw [← Measure.map_apply (measurable_pi_apply i) ms, (measurePreserving_eval
      (μ := fun _ : Fin n => P) i).map_eq]
  have hr : rate (copies P n) Y l = (n:ℝ)*P.real (f ⁻¹' Ioi l) := by
    simp only [rate,hp,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  have h := hit_shortage_probability mY hi l (hr.symm ▸ hmean)
  simpa only [hits,Ranks.upperCount_eq,Y] using h

theorem two_tail_shortage_scaled {n : ℕ} {ε t μ : ℝ} {P : Measure ℝ}
    (z : Ranks.Zone n ε t) (hμ : μ ∈ Icc (-1:ℝ) 1) (hp : InBand μ ε P) :
    ((copies P n).real {y | Ranks.upperCount y (treeBaseTail t) < ranks t ε} ≤
      12000*radius ε^2/t^6) ∧
    ((copies P n).real {y | Ranks.upperCount (fun i => -y i) (treeBaseTail t) < ranks t ε} ≤
      12000*radius ε^2/t^6) := by
  let _ := hp.1
  have hbase := baseline_hit_expectation z hμ hp
  have hplus := iid_hit_shortage (P := P) (f := id) (treeBaseTail t) measurable_id
    (by simpa only [preimage_id] using hbase.1)
  have hset : (fun x : ℝ => -x) ⁻¹' Ioi (treeBaseTail t) = Iio (-treeBaseTail t) := by
    ext x
    change treeBaseTail t < -x ↔ x < -treeBaseTail t
    constructor <;> intro h <;> linarith
  have hminus := iid_hit_shortage (P := P) (f := fun x : ℝ => -x) (treeBaseTail t) measurable_neg
    (by rw [hset]; exact hbase.2)
  exact ⟨hplus.trans z.shortage_exponential_remainder,hminus.trans z.shortage_exponential_remainder⟩

end Search

namespace TreeSearchParameters

variable (c : TreeSearchParameters)

theorem cost_overflow_remainder {ε : ℝ} (z : Ranks.Zone c.searchCount ε c.t)
    (hD : 1 ≤ c.divisor) :
    (4*(c.blockSize:ℝ)^2)/(9*c.blocks) ≤ (2048/3)*radius ε^2/c.t^5 := by
  have ht : 1 ≤ c.t := by linarith [z.big]
  apply (c.cost_overflow_ratio (c.blocks_pos_zone z hD)).trans
  have hb : (c.blockSize:ℝ) ≤ c.t^2 := by
    simpa only [Nat.cast_pow,Nat.cast_ofNat] using treeInitialPower_size_le c.feedback ht hD
  exact (mul_le_mul_of_nonneg_left (z.tree_overflow_remainder hb) (by norm_num : (0:ℝ) ≤ 8/9)).trans_eq
    (by ring)

theorem actual_abort_remainder {μ ε : ℝ} {P : Measure ℝ}
    (z : Ranks.Zone c.searchCount ε c.t) (hp : InBand μ ε P)
    (hD : 16384 ≤ c.divisor)
    (hpcount : c.pilotCount = ⌈(c.searchCount:ℝ)/c.t^2⌉₊)
    (hextra : (∑ j ∈ Finset.range (c.feedback+1), c.extraMeanCost j) ≤ 1/2) :
    ((uniformSample c.labelCount).prod (copies P c.totalReports)).real
      {w | (c.actualState (c.feedback+1) w).stopped = true} ≤
      (2048/3)*radius ε^2/c.t^5+(3538944:ℝ)*radius ε^2/c.t^7 := by
  have ht : 1 ≤ c.t := by linarith [z.big]
  have hB := c.blocks_pos_zone z (by linarith)
  have h := c.actual_abort_probability hp ⟨z.sel.1.le,z.sel.2⟩ ht hD hB hpcount hextra
  exact h.trans (add_le_add (c.cost_overflow_remainder z (by linarith)) z.pilot_exponential_remainder)

end TreeSearchParameters
end
end V8.RealModel

