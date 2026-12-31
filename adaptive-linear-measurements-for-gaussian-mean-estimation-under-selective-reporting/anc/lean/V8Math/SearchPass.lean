import V8Math.SearchTails

open Real MeasureTheory ProbabilityTheory Set
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 200000

namespace V8.RealModel
noncomputable section
namespace Search

variable {I : Type}

/-- One node's signed sum centered at the pilot mean. -/
def centeredNode (s : Finset I) (ν : ℝ) (y : I → ℝ) : ℝ := ∑ i ∈ s, (y i-ν)

private theorem centeredNode_shift (s : Finset I) (ν pilot : ℝ) (y : I → ℝ) :
    centeredNode s pilot y = centeredNode s ν y + (s.card:ℝ)*(ν-pilot) := by
  unfold centeredNode
  simp_rw [show ∀ i, y i-pilot = y i-ν+(ν-pilot) from fun _ => by ring]
  rw [Finset.sum_add_distrib,Finset.sum_const,nsmul_eq_mul]

private theorem pilot_drift {s : Finset I} {ν pilot t : ℝ} (ht : 0 < t)
    (hs : (s.card:ℝ) ≤ t^2) (hp : |pilot-ν| ≤ 1/(16*t)) :
    |(s.card:ℝ)*(ν-pilot)| ≤ t/16 := by
  rw [abs_mul,abs_of_nonneg (Nat.cast_nonneg _),abs_sub_comm]
  calc
    _ ≤ (s.card:ℝ)*(1/(16*t)) := mul_le_mul_of_nonneg_left hp (by positivity)
    _ ≤ t^2*(1/(16*t)) := mul_le_mul_of_nonneg_right hs (by positivity)
    _ = _ := by field_simp

private theorem exp_node_tail {t c a : ℝ} (hc : 0 < c) (ha : (9:ℝ) ≤ 256*a^2) :
    exp (-(a*t)^2/(9*c)) ≤ exp (-t^2/(256*c)) := by
  apply exp_le_exp.mpr
  rw [div_le_div_iff₀ (show 0 < 9*c by positivity) (show 0 < 256*c by positivity)]
  nlinarith only [mul_nonneg (sub_nonneg.mpr ha) (mul_nonneg (sq_nonneg t) hc.le)]

/-- First tail bound of (treepass) for a fixed successful pilot value. -/
theorem node_pass_probability [Fintype I] {μ ε t pilot : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) {s : Finset I}
    (ht : 0 < t) (hs : 0 < s.card) (hst : (s.card:ℝ) ≤ t^2)
    (hpilot : |pilot-(∫ x, x ∂P)| ≤ 1/(16*t)) :
    (listLaw I P).real {y | t/2 < |centeredNode s pilot y|} ≤
      2*exp (-t^2/(256*s.card)) := by
  let _ := hp.1
  let ν := ∫ x, x ∂P
  have hd := pilot_drift (s:=s) (ν:=ν) ht hst hpilot
  have hset : {y | t/2 < |centeredNode s pilot y|} ⊆
      {y | (7/16)*t ≤ |centeredNode s ν y|} := by
    intro y hy
    change t/2 < |centeredNode s pilot y| at hy
    change (7/16)*t ≤ |centeredNode s ν y|
    rw [centeredNode_shift s ν pilot y] at hy
    have h := abs_add_le (centeredNode s ν y) ((s.card:ℝ)*(ν-pilot))
    linarith only [hy,h,hd]
  have hs0 : 0 < (s.card:ℝ) := by exact_mod_cast hs
  apply (measureReal_mono hset).trans
  have htail := hp.centered_sum_abs_tail he s (show 0 ≤ (7/16)*t by positivity)
  exact htail.trans (mul_le_mul_of_nonneg_left (exp_node_tail hs0 (by norm_num)) (by norm_num))

/-- On a hit and a failed expansion, the remaining centered sum must be large. -/
theorem node_miss_remainder [DecidableEq I] {ν pilot t : ℝ} {s : Finset I} {i : I} {y : I → ℝ}
    (hti : 0 < t) (hsi : i ∈ s) (hst : (s.card:ℝ) ≤ t^2)
    (hpilot : |pilot-ν| ≤ 1/(16*t)) (hhit : 3*t/4 ≤ |y i-ν|)
    (hmiss : |centeredNode s pilot y| ≤ t/2) :
    3*t/16 ≤ |centeredNode (s.erase i) ν y| := by
  classical
  have hd := pilot_drift (s:=s) hti hst hpilot
  have hsum := centeredNode_shift s ν pilot y
  have he : centeredNode s ν y = centeredNode s pilot y-(s.card:ℝ)*(ν-pilot) := by
    linarith only [hsum]
  have hc : |centeredNode s ν y| ≤ t/2+t/16 := by
    rw [he,sub_eq_add_neg]
    exact (abs_add_le _ _).trans (add_le_add hmiss (by simpa only [abs_neg] using hd))
  have hr : centeredNode (s.erase i) ν y + (y i-ν) = centeredNode s ν y :=
    Finset.sum_erase_add s (fun j => y j-ν) hsi
  have hEq : y i-ν = centeredNode s ν y-centeredNode (s.erase i) ν y := by
    linarith only [hr]
  rw [hEq,sub_eq_add_neg] at hhit
  have hh := abs_add_le (centeredNode s ν y) (-centeredNode (s.erase i) ν y)
  rw [abs_neg] at hh
  linarith only [hh,hhit,hc]

/-- The joint mass of a hit and a failed expansion is bounded by the hit mass
times the tail bound; thus the estimate is conditional on the hit alone. -/
theorem node_miss_hit_mass [Fintype I] [DecidableEq I] {μ ε t pilot : ℝ} {P : Measure ℝ}
    (hp : InBand μ ε P) (he : ε ∈ Icc (0:ℝ) (1/2)) {s : Finset I} {i : I}
    (hti : 0 < t) (hsi : i ∈ s) (hcard : 2 ≤ s.card) (hst : (s.card:ℝ) ≤ t^2)
    (hpilot : |pilot-(∫ x, x ∂P)| ≤ 1/(16*t)) {A : Set ℝ} (mA : MeasurableSet A)
    (hA : ∀ x ∈ A, 3*t/4 ≤ |x-(∫ y, y ∂P)|) :
    let H := (Function.eval i) ⁻¹' A
    (listLaw I P).real (H ∩ {y | |centeredNode s pilot y| ≤ t/2}) ≤
      (listLaw I P).real H * (2*exp (-t^2/(256*s.card))) := by
  intro H
  let _ := hp.1
  let ν := ∫ x, x ∂P
  let X := fun j (y : I → ℝ) => y j-ν
  let B := (fun x : ℝ => x+ν) ⁻¹' A
  let C := {x : ℝ | (3/16)*t ≤ |x|}
  have hH : H = X i ⁻¹' B := by
    ext y
    simp [H,B,X]
  have mB : MeasurableSet B := (measurable_id'.add_const ν) mA
  have mC : MeasurableSet C :=
    measurableSet_le measurable_const (show Measurable (fun x : ℝ => |x|) by fun_prop)
  have hInd := (iIndepFun_pi (μ:=fun _ : I => P) (X:=fun _ => id)
    (fun _ => aemeasurable_id)).comp (fun _ x => x-ν)
      (fun _ => measurable_id'.sub_const _)
  have hMeas (j : I) : Measurable ((fun x : ℝ => x-ν) ∘ fun y : I → ℝ => id (y j)) := by
    change Measurable (fun y : I → ℝ => y j-ν)
    exact (show Measurable (fun y : I → ℝ => y j) from measurable_pi_apply j).sub_const ν
  have hInd' := hInd.indepFun_finsetSum_of_notMem hMeas (Finset.notMem_erase i s)
  have hProd := hInd'.symm.measure_inter_preimage_eq_mul B C mB mC
  simp only [Function.comp_def,id_eq] at hProd
  have hSum : (∑ j ∈ s.erase i, fun y : I → ℝ => y j-ν) = centeredNode (s.erase i) ν := by
    funext y
    simp [Finset.sum_apply,centeredNode]
  rw [hSum] at hProd
  have hProd' : (listLaw I P).real (H ∩ {y | (3/16)*t ≤ |centeredNode (s.erase i) ν y|}) =
      (listLaw I P).real H * (listLaw I P).real {y | (3/16)*t ≤ |centeredNode (s.erase i) ν y|} := by
    have hR : {y | (3/16)*t ≤ |centeredNode (s.erase i) ν y|} =
        (fun y => centeredNode (s.erase i) ν y) ⁻¹' C := rfl
    rw [hH,hR]
    simpa only [Measure.real_def,ENNReal.toReal_mul,X] using congrArg ENNReal.toReal hProd
  have hSet : H ∩ {y | |centeredNode s pilot y| ≤ t/2} ⊆
      H ∩ {y | (3/16)*t ≤ |centeredNode (s.erase i) ν y|} := by
    intro y hy
    refine ⟨hy.1,?_⟩
    have hHit : y i ∈ A := hy.1
    have h := node_miss_remainder hti hsi hst hpilot (hA _ hHit) hy.2
    change (3/16)*t ≤ _
    simpa only [mul_div_assoc,div_mul_eq_mul_div] using h
  have htail := hp.centered_sum_abs_tail he (s.erase i) (show 0 ≤ (3/16)*t by positivity)
  have hs₀ : 0 < ((s.erase i).card:ℝ) := by
    have hn : 0 < (s.erase i).card := by
      rw [Finset.card_erase_of_mem hsi]
      omega
    exact_mod_cast hn
  have hsle : ((s.erase i).card:ℝ) ≤ s.card := by exact_mod_cast Finset.card_erase_le
  have hExp : exp (-(3/16*t)^2/(9*(s.erase i).card)) ≤ exp (-t^2/(256*s.card)) := by
    apply (exp_node_tail hs₀ (by norm_num : (9:ℝ) ≤ 256*(3/16)^2)).trans
    apply exp_le_exp.mpr
    rw [neg_div,neg_div,neg_le_neg_iff]
    exact div_le_div_of_nonneg_left (sq_nonneg _) (by positivity)
      (mul_le_mul_of_nonneg_left hsle (by norm_num))
  exact (measureReal_mono hSet).trans (hProd'.trans_le
    (mul_le_mul_of_nonneg_left (htail.trans (mul_le_mul_of_nonneg_left hExp (by norm_num)))
      measureReal_nonneg))

end Search
end
end V8.RealModel

