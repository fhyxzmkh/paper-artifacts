import V8Math.ScreenSelectionRank
import V8Math.ScreenSelectionMean

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 460000

namespace V8.RealModel.ScreenGrid
noncomputable section

open Ranks

private theorem orderTotal_meas {n : ℕ} (k : ℕ) {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (Ranks.total (n := n) k f) :=
  Finset.measurable_sum _ fun i _ => (mf.comp (order_meas i)).const_mul (entry k i)

private theorem orderTotal_bound {n : ℕ} (k : ℕ) {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (u : Reports n) : |total k f u| ≤ n*C := by
  unfold total
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => by
      rw [abs_mul,abs_of_nonneg (entry_bounds _ _).1]
      exact (mul_le_of_le_one_left (abs_nonneg _) (entry_bounds _ _).2).trans (hC _)
    _ = _ := by simp

def selectedTest {n : ℕ} (r : Fin (n+1)) (A M : ℝ) (f : ℝ → ℝ)
    (z : ℝ × Reports (n+1)) :=
  if z.1 ≤ order r z.2 then A*((f z.1+total r.val f z.2)/((r.val+1:ℕ):ℝ))-M else 0

def selectedScore {n : ℕ} (r : Fin (n+1)) (A M : ℝ) (f : ℝ → ℝ) (x : ℝ) :=
  ∫ v, selectedTest r A M f (x,v) ∂uniformSample (n+1)

theorem selectedTest_meas {n : ℕ} (r : Fin (n+1)) (A M : ℝ) {f : ℝ → ℝ}
    (mf : Measurable f) : Measurable (selectedTest r A M f) :=
  Measurable.ite (measurableSet_le measurable_fst ((order_meas r).comp measurable_snd))
    ((((mf.comp measurable_fst).add ((orderTotal_meas r.val mf).comp measurable_snd)).div_const
      _).const_mul A |>.sub_const M) measurable_const

theorem selectedScore_meas {n : ℕ} (r : Fin (n+1)) (A M : ℝ) {f : ℝ → ℝ}
    (mf : Measurable f) : Measurable (selectedScore r A M f) :=
  ((selectedTest_meas r A M mf).stronglyMeasurable.integral_prod_right'
      (ν := uniformSample (n+1))).measurable

theorem selectedTest_bound {n : ℕ} (r : Fin (n+1)) (A M : ℝ) {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ x, |f x| ≤ C) (z : ℝ×Reports (n+1)) :
    |selectedTest r A M f z| ≤ |A| * ((C+(n+1:ℝ)*C)/((r.val+1:ℕ):ℝ))+|M| := by
  have hC' := (abs_nonneg _).trans (hC 0)
  unfold selectedTest
  split_ifs
  · have he : ∀ y : ℝ, |y-M| ≤ |y|+|M| := fun y => by
      simpa only [sub_zero,zero_sub,abs_neg] using abs_sub_le y 0 M
    refine (he _).trans (add_le_add_left ?_ _)
    rw [abs_mul,abs_div,abs_of_nonneg (show 0 ≤ ((r.val+1:ℕ):ℝ) by positivity)]
    apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
    apply div_le_div_of_nonneg_right _ (by positivity)
    exact (abs_add_le _ _).trans (add_le_add (hC _) (by
      simpa only [Nat.cast_add,Nat.cast_one] using orderTotal_bound r.val hC z.2))
  · rw [abs_zero]; positivity

theorem selection_derivative_integral {n : ℕ} (r : Fin (n+1)) (A M : ℝ)
    {f q : ℝ → ℝ} (mf : Measurable f) (mq : Measurable q)
    {C D : ℝ} (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |q x| ≤ D) :
    (∫ u, (A*average (r.val+1) f u-M)*average (r.val+1) q u ∂uniformSample (n+2)) =
      ((n+2:ℝ)/((r.val+1:ℕ):ℝ))*
        (∫ x, q x*selectedScore r A M f x ∂uniformCoin) := by
  let P := uniformSample (n+2)
  let K := ((r.val+1:ℕ):ℝ)
  let H (z : ℝ × Reports (n+1)) := q z.1*selectedTest r A M f z
  let L (j : Fin (n+2)) (u : Reports (n+2)) := H (u j,fun i => u (j.succAbove i))
  have mH : Measurable H := (mq.comp measurable_fst).mul (selectedTest_meas r A M mf)
  have hD' := (abs_nonneg _).trans (hD 0)
  have hInt : Integrable H (uniformCoin.prod (uniformSample (n+1))) := Integrable.of_bound
    mH.aestronglyMeasurable (D*(|A| * ((C+(n+1:ℝ)*C)/K)+|M|)) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      unfold H
      rw [abs_mul]
      exact mul_le_mul (hD _) (selectedTest_bound r A M hC z) (abs_nonneg _) hD')
  have he : (fun u => (A*average (r.val+1) f u-M)*average (r.val+1) q u) =ᵐ[P] fun u =>
      (∑ j, L j u)/K := by
    filter_upwards [distinct (n+2)] with u hu
    rw [average_selected_sum hu (r.val+1) q,← mul_div_assoc,Finset.mul_sum]
    congr 1
    apply Finset.sum_congr rfl
    intro i _
    by_cases h : preceding u i < r.val+1
    · have hS := (selected_iff_drop_pivot r i u).mp h
      simp only [ite_eq_left h,L,H,selectedTest,ite_eq_left hS,average_drop_selected r i hu h]
      ring
    · have hS := mt (selected_iff_drop_pivot r i u).mpr h
      simp only [ite_eq_right h,L,H,selectedTest,ite_eq_right hS,mul_zero]
  have hL (i : Fin (n+2)) : Integrable (L i) P :=
    ((split i).integrable_comp mH.aestronglyMeasurable).mpr hInt
  have hstep (i : Fin (n+2)) : (∫ u, L i u ∂P) =
      ∫ x, q x*selectedScore r A M f x ∂uniformCoin := by
    have h := preserved_integral (split i) mH
    rw [integral_prod _ hInt] at h
    refine h.symm.trans (integral_congr_ae (ae_of_all _ fun x => ?_))
    change (∫ y, q x*selectedTest r A M f (x,y) ∂uniformSample (n+1)) = _
    exact integral_const_mul _ _
  rw [integral_congr_ae he,integral_div,integral_finsetSum _ (fun i _ => hL i)]
  simp_rw [hstep]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  unfold K
  push_cast
  ring

theorem selectedScore_eq {n : ℕ} (r : Fin (n+1)) (A M : ℝ)
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} (hC : ∀ x, f x ∈ Icc 0 C)
    {x : ℝ} (hx : x ∈ Ico (0:ℝ) 1) :
    selectedScore r A M f x = (selectionLaw r).real (Ici x)*(A*selectedAverageMean r C f x-M) := by
  let P := uniformSample (n+1)
  let μ := selectionLaw r
  let E : Set (Reports (n+1)) := {u | x ≤ order r u}
  let T := total (n := n+1) r.val f
  let K := ((r.val+1:ℕ):ℝ)
  let w := (Ici x).indicator (fun _ => (1:ℝ))
  have mE : MeasurableSet E := measurableSet_le measurable_const (order_meas r)
  have mW : Measurable w := measurable_const.indicator measurableSet_Ici
  have hC' (z : ℝ) : |f z| ≤ C := (abs_of_nonneg (hC z).1).trans_le (hC z).2
  have iT : Integrable T (P.restrict E) :=
    Integrable.of_bound (orderTotal_meas r.val mf).aestronglyMeasurable ((n+1:ℝ)*C)
      (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; simpa [T,Nat.cast_add] using orderTotal_bound r.val hC' u)
  have hE : P.real E = μ.real (Ici x) := by
    change P.real (order r ⁻¹' Ici x) = (P.map (order r)).real (Ici x)
    rw [Measure.real_def,Measure.real_def,Measure.map_apply (order_meas r) measurableSet_Ici]
  have hT : (∫ u in E, T u ∂P) =
      (r.val:ℝ)*(∫ t in Ici x, boundedRunningMean C f t ∂μ) := by
    have h := total_before_rank_test r mf mW hC' (D:=1) (fun z => by by_cases hz : x ≤ z <;> simp [w,hz])
    have h₁ (u : Reports (n+1)) : w (order r u)*T u = E.indicator T u := by
      by_cases h : u ∈ E
      · have hu : order r u ∈ Ici x := h
        dsimp only [w]
        rw [indicator_of_mem hu,indicator_of_mem h,one_mul]
      · have hu : order r u ∉ Ici x := h
        dsimp only [w]
        rw [indicator_of_notMem hu,indicator_of_notMem h,zero_mul]
    have h₂ : (fun u : Reports (n+1) =>
        w (order r u)*((r.val:ℝ)*onePivotMean f (order r u))) =ᵐ[P]
        (fun u => (r.val:ℝ) * (Ici x).indicator (boundedRunningMean C f) (order r u)) := by
      filter_upwards [order_interior (n+1)] with u hu
      have hi := hu r
      by_cases h : x ≤ order r u <;> simp only [w,indicator,mem_Ici,onePivotMean,ite_eq_left hi,
        boundedRunningMean,ite_eq_right hi.1.not_ge,ite_eq_left hi.2,h,ite_true,ite_false,zero_mul,mul_zero,one_mul]
    change (∫ u, w (order r u)*T u ∂P) = _ at h
    simp_rw [h₁] at h
    rw [integral_indicator mE,integral_congr_ae h₂,integral_const_mul,
      ← preserved_integral (selectionLaw_preserving r)
        ((boundedRunningMean_meas C mf).indicator measurableSet_Ici),
      integral_indicator measurableSet_Ici] at h
    exact h
  have hE' : 0 < μ.real (Ici x) := selectionLaw_survival_pos r hx
  unfold selectedScore
  have h (v : Reports (n+1)) :
      selectedTest r A M f (x,v) = E.indicator (fun v => (A/K)*(f x+T v)-M) v := by
    by_cases hv : v ∈ E
    · have hT := show x ≤ order r v from hv
      simp only [selectedTest,ite_eq_left hT,indicator_of_mem hv,T,K]
      ring
    · have hT := show ¬x ≤ order r v from hv
      simp only [selectedTest,ite_eq_right hT,indicator_of_notMem hv]
  simp_rw [h]
  let S (v : Reports (n+1)) := f x+T v
  have iS : Integrable S (P.restrict E) := (integrable_const _).add iT
  have hSub : (∫ v in E, (A/K)*S v-M ∂P) = (∫ v in E, (A/K)*S v ∂P)-(∫ _ in E, M ∂P) :=
    integral_sub (iS.const_mul _) (integrable_const _)
  have hMul : (∫ v in E, (A/K)*S v ∂P) = (A/K)*(∫ v in E, S v ∂P) := integral_const_mul _ _
  have hAdd : (∫ v in E, S v ∂P) = (∫ _ in E, f x ∂P)+(∫ v in E, T v ∂P) :=
    integral_add (integrable_const _) iT
  rw [integral_indicator mE]
  change (∫ v in E, (A/K)*S v-M ∂P) = μ.real (Ici x)*(A*selectedAverageMean r C f x-M)
  rw [hSub,hMul,hAdd,setIntegral_const,setIntegral_const,smul_eq_mul,smul_eq_mul,hE,hT,
    selectedAverageMean,survivalMean]
  change _ = μ.real (Ici x)*(A*((f x+(r.val:ℝ)*((∫ t in Ici x, boundedRunningMean C f t ∂μ)/
    μ.real (Ici x)))/K)-M)
  field_simp [hE'.ne',show K ≠ 0 by unfold K; positivity]

end
end V8.RealModel.ScreenGrid
