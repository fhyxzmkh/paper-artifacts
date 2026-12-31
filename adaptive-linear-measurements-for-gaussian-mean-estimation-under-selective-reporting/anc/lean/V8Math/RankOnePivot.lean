import V8Math.PivotCountFactor
import V8Math.OrderEvent

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 650000

namespace V8.RealModel.Ranks
noncomputable section

theorem belowProfileSum_meas {n : ℕ} {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (fun z : ℝ × Reports n => belowProfileSum f z.1 z.2) := by
  unfold belowProfileSum
  apply Finset.measurable_sum
  intro i _
  let h : ℝ × Reports n → ℝ := fun z => z.2 i
  have mh : Measurable h := (measurable_pi_apply i).comp measurable_snd
  exact Measurable.ite (measurableSet_lt mh measurable_fst) (mf.comp mh) measurable_const

theorem belowProfileSum_bound {n : ℕ} {f : ℝ → ℝ} {C : ℝ}
    (hC : ∀ a, |f a| ≤ C) (x : ℝ) (z : Reports n) : |belowProfileSum f x z| ≤ n*C := by
  unfold belowProfileSum
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => by
      split_ifs
      · exact hC _
      · exact abs_zero.trans_le ((abs_nonneg _).trans (hC 0))
    _ = _ := by simp

theorem total_before_rank {n : ℕ} {u : Reports n} (hu : Function.Injective u) (r : Fin n)
    (f : ℝ → ℝ) : total r.val f u = belowProfileSum f (order r u) u := by
  unfold belowProfileSum
  rw [← Equiv.sum_comp (Tuple.sort u) (fun j => if u j < order r u then f (u j) else 0)]
  apply Finset.sum_congr rfl
  intro j _
  change entry r.val j*f (order j u) = if order j u < order r u then f (order j u) else 0
  simp only [(order_strict hu).lt_iff_lt]
  change (if j < r then (1:ℝ) else 0)*f (order j u) = _
  split_ifs <;> simp

private theorem below_split_at {n : ℕ} (u : Reports (n+1)) (i : Fin (n+1)) (x : ℝ) :
    below u x = (if u i < x then 1 else 0)+below (fun j => u (i.succAbove j)) x := by
  unfold below
  exact Fin.sum_univ_succAbove _ i

theorem below_sum_conditioned (n a : ℕ) {x : ℝ} (hx : x ∈ Ioo (0:ℝ) 1)
    {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ} (hC : ∀ t, |f t| ≤ C) :
    (∫ u in {u | below u x = a}, belowProfileSum f x u ∂uniformSample n) =
      (a:ℝ)*lowerConditionalMean f x*(uniformSample n).real {u | below u x = a} := by
  cases n with
  | zero =>
    by_cases h : a = 0
    · simp [h,belowProfileSum]
    · simp [below,belowProfileSum,Ne.symm h]
  | succ n =>
    let P := uniformSample (n+1)
    let U : Set (Reports (n+1)) := {u | below u x = a}
    let T : Set (Reports n) := {u | 1+below u x = a}
    let K := (Iio x).indicator f
    let J := (Iio x).indicator (fun _ => (1:ℝ))
    let H := T.indicator (fun _ => (1:ℝ))
    let L := lowerConditionalMean f x
    let g (i : Fin (n+1)) := U.indicator (fun u => K (u i))
    let c (i : Fin (n+1)) := U.indicator (fun u => J (u i))
    have mU : MeasurableSet U := below_meas measurable_id measurable_const (measurableSet_singleton _)
    have mT : MeasurableSet T :=
      (measurable_const.add (below_meas measurable_id measurable_const)) (measurableSet_singleton _)
    have mK : Measurable K := mf.indicator measurableSet_Iio
    have mJ : Measurable J := measurable_const.indicator measurableSet_Iio
    have mH : Measurable H := measurable_const.indicator mT
    have hg (i : Fin (n+1)) :
        (∫ u, g i u ∂P) = ∫ z : ℝ × Reports n, K z.1*H z.2 ∂uniformCoin.prod (uniformSample n) := by
      have mhh : Measurable (fun z : ℝ×Reports n => K z.1*H z.2) :=
        (mK.comp measurable_fst).mul (mH.comp measurable_snd)
      rw [preserved_integral (split i) mhh]
      apply integral_congr_ae
      apply ae_of_all
      intro u
      simp only [g,U,K,H,T,indicator,mem_ofPred_eq,mem_Iio]
      by_cases h : u i < x
      · have hEq := below_split_at u i x
        simp only [h,ite_true] at hEq
        by_cases hB : 1+below (fun j => u (i.succAbove j)) x = a
        · have hh := hEq.trans hB
          simp [h,hB,hh]
        · have hh : below u x ≠ a := fun he => hB (hEq.symm.trans he)
          simp [h,hB,hh]
      · simp [h]
    have hc (i : Fin (n+1)) :
        (∫ u, c i u ∂P) = ∫ z : ℝ × Reports n, J z.1*H z.2 ∂uniformCoin.prod (uniformSample n) := by
      have mhh : Measurable (fun z : ℝ×Reports n => J z.1*H z.2) :=
        (mJ.comp measurable_fst).mul (mH.comp measurable_snd)
      rw [preserved_integral (split i) mhh]
      apply integral_congr_ae
      apply ae_of_all
      intro u
      simp only [c,U,J,H,T,indicator,mem_ofPred_eq,mem_Iio]
      by_cases h : u i < x
      · have hEq := below_split_at u i x
        simp only [h,ite_true] at hEq
        by_cases hB : 1+below (fun j => u (i.succAbove j)) x = a
        · have hh := hEq.trans hB
          simp [h,hB,hh]
        · have hh : below u x ≠ a := fun he => hB (hEq.symm.trans he)
          simp [h,hB,hh]
      · simp [h]
    have hK : (∫ u, K u ∂uniformCoin) = L * ∫ u, J u ∂uniformCoin := by
      rw [integral_indicator measurableSet_Iio,integral_indicator measurableSet_Iio,
        setIntegral_const,smul_eq_mul,mul_one]
      rw [coin_prob (Ioo_subset_Icc_self hx)]
      unfold L lowerConditionalMean
      field_simp [hx.1.ne']
    have he (i : Fin (n+1)) : (∫ u, g i u ∂P) = L * ∫ u, c i u ∂P := by
      rw [hg,hc,integral_prod_mul,integral_prod_mul,hK,mul_assoc]
    have gi (i : Fin (n+1)) : Integrable (g i) P := Integrable.of_bound
      ((mK.comp (measurable_pi_apply i)).indicator mU).aestronglyMeasurable C
      (ae_of_all _ fun u => by
        rw [Real.norm_eq_abs]
        by_cases h : u ∈ U <;> by_cases hx' : u i < x
        all_goals simp [g,K,indicator,h,hx',hC,(abs_nonneg _).trans (hC 0)])
    have ci (i : Fin (n+1)) : Integrable (c i) P := Integrable.of_bound
      ((mJ.comp (measurable_pi_apply i)).indicator mU).aestronglyMeasurable 1
      (ae_of_all _ fun u => by
        by_cases h : u ∈ U <;> by_cases hx' : u i < x
        all_goals simp [c,J,indicator,h,hx'])
    have hsum (u : Reports (n+1)) : U.indicator (belowProfileSum f x) u = ∑ i, g i u := by
      by_cases h : u ∈ U <;> simp [belowProfileSum,g,K,indicator,h]
    have hcount (u : Reports (n+1)) :
        (∑ i, c i u) = U.indicator (fun _ => (a:ℝ)) u := by
      by_cases h : u ∈ U
      · have he : (a:ℝ) = (below u x:ℝ) := congrArg Nat.cast h.symm
        simp [c,J,indicator,h,he,below]
      · simp [c,indicator,h]
    change (∫ u in U, belowProfileSum f x u ∂P) = _*_*P.real U
    simp_rw [← integral_indicator mU,hsum]
    rw [integral_finsetSum _ (fun i _ => gi i)]
    simp_rw [he]
    rw [← Finset.mul_sum,← integral_finsetSum _ (fun i _ => ci i)]
    simp_rw [hcount]
    rw [integral_indicator mU,setIntegral_const,smul_eq_mul]
    ring

def onePivotMean (f : ℝ → ℝ) (x : ℝ) :=
  if x ∈ Ioo (0:ℝ) 1 then lowerConditionalMean f x else 0

theorem onePivotMean_meas {f : ℝ → ℝ} (mf : Measurable f) : Measurable (onePivotMean f) :=
  Measurable.ite measurableSet_Ioo (lowerConditionalMean_meas mf) measurable_const

theorem onePivotMean_bound {f : ℝ → ℝ} (mf : Measurable f) {C : ℝ}
    (hC : ∀ t, |f t| ≤ C) (x : ℝ) : |onePivotMean f x| ≤ C := by
  by_cases h : x ∈ Ioo (0:ℝ) 1
  · rw [onePivotMean,ite_eq_left h]
    exact lowerConditionalMean_bound (Ioo_subset_Ioc_self h) mf hC
  · rw [onePivotMean,ite_eq_right h,abs_zero]
    exact (abs_nonneg _).trans (hC 0)

theorem total_before_rank_test {n : ℕ} (r : Fin (n+1)) {f w : ℝ → ℝ}
    (mf : Measurable f) (mw : Measurable w) {C D : ℝ}
    (hC : ∀ x, |f x| ≤ C) (hD : ∀ x, |w x| ≤ D) :
    (∫ u, w (order r u)*total r.val f u ∂uniformSample (n+1)) =
      ∫ u, w (order r u)*((r.val:ℝ)*onePivotMean f (order r u)) ∂uniformSample (n+1) := by
  let P := uniformSample (n+1)
  let H (z : ℝ×Reports n) := if below z.2 z.1 = r.val then w z.1*belowProfileSum f z.1 z.2 else 0
  let A (x : ℝ) := w x*((r.val:ℝ)*onePivotMean f x)
  let p (i : Fin (n+1)) (u : Reports (n+1)) := H (u i,fun j => u (i.succAbove j))
  have mH : Measurable H := Measurable.ite
    (below_meas measurable_snd measurable_fst (measurableSet_singleton _))
    ((mw.comp measurable_fst).mul (belowProfileSum_meas mf)) measurable_const
  have mA : Measurable A := mw.mul ((onePivotMean_meas mf).const_mul _)
  have hD' := (abs_nonneg _).trans (hD 0)
  have hC' := (abs_nonneg _).trans (hC 0)
  have hH : Integrable H (uniformCoin.prod (uniformSample n)) :=
    Integrable.of_bound mH.aestronglyMeasurable (D*((n:ℝ)*C)) (ae_of_all _ fun z => by
      rw [Real.norm_eq_abs]
      unfold H
      split_ifs
      · rw [abs_mul]
        exact mul_le_mul (hD _) (belowProfileSum_bound hC _ _) (abs_nonneg _) hD'
      · rw [abs_zero]; positivity)
  have hA : Integrable A uniformCoin := Integrable.of_bound mA.aestronglyMeasurable
    (D*((r.val:ℝ)*C)) (ae_of_all _ fun x => by
      rw [Real.norm_eq_abs]
      unfold A
      rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ (r.val:ℝ) by positivity)]
      exact mul_le_mul (hD _) (mul_le_mul_of_nonneg_left (onePivotMean_bound mf hC _) (by positivity))
        (mul_nonneg (by positivity) (abs_nonneg _)) hD')
  have he : (fun u => w (order r u)*total r.val f u) =ᵐ[P] (fun u => ∑ i, p i u) := by
    filter_upwards [distinct (n+1)] with u hu
    rw [Finset.sum_eq_single_of_mem (Tuple.sort u r) (Finset.mem_univ _) ]
    · have hr := preceding_order hu r
      unfold p H
      rw [← split_rank,ite_eq_left hr,total_before_rank hu]
      unfold belowProfileSum
      rw [Fin.sum_univ_succAbove _ (Tuple.sort u r)]
      simp only [order,lt_irrefl,ite_false,zero_add]
      rfl
    · intro i _ hi
      have hn : preceding u i ≠ r.val := by
        intro h
        apply hi
        apply hu
        exact coordinate_eq_order_of_preceding hu r i h
      have he : below (fun j => u (i.succAbove j)) (u i) ≠ r.val := by
        simpa only [split_rank] using hn
      simp [p,H,he]
  have hp (i : Fin (n+1)) : Integrable (p i) P :=
    ((split i).integrable_comp mH.aestronglyMeasurable).mpr hH
  have hstep (i : Fin (n+1)) : (∫ u, p i u ∂P) =
      ∫ x, A x*binWeight n r.val x ∂uniformCoin := by
    have h := preserved_integral (split i) mH
    rw [integral_prod _ hH] at h
    refine h.symm.trans (integral_congr_ae ?_)
    filter_upwards [coin_interior] with x hx
    let E := {u : Reports n | below u x = r.val}
    have mE : MeasurableSet E :=
      below_meas measurable_id measurable_const (measurableSet_singleton _)
    have ee (u : Reports n) : H (x,u) = w x * E.indicator (belowProfileSum f x) u := by
      by_cases h : below u x = r.val <;> simp [H,E,indicator,h]
    simp_rw [ee]
    rw [integral_const_mul,integral_indicator mE,below_sum_conditioned n r.val hx mf hC]
    have ec : (uniformSample n).real E = binWeight n r.val x :=
      chance_eq (Ioo_subset_Icc_self hx) n r.val
    rw [ec]
    simp only [A,onePivotMean,ite_eq_left hx,mul_assoc]
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ => hp i)]
  change _ = ∫ u, A (order r u) ∂P
  rw [(order_eval r mA hA).2]
  simp_rw [hstep]
  rw [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,← integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all
  intro x
  unfold density
  push_cast
  ring

end
end V8.RealModel.Ranks
