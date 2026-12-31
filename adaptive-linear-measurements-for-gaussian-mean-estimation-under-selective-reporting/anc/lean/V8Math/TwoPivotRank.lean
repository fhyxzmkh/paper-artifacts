import V8Math.OrderMarginal
import V8Math.OrderInverse

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 600000

namespace V8.RealModel.Ranks
noncomputable section

variable {n : ℕ}

def twoPivotMark (r s : ℕ) (f : ℝ → ℝ → ℝ) (z : ℝ × (ℝ × Reports n)) :=
  if z.1 < z.2.1 ∧ below z.2.2 z.1 = r ∧ below z.2.2 z.2.1 = s then f z.1 z.2.1 else 0

theorem twoPivotMark_meas (r s : ℕ) {f : ℝ → ℝ → ℝ}
    (mf : Measurable (fun v : ℝ × ℝ => f v.1 v.2)) :
    Measurable (twoPivotMark (n := n) r s f) := by
  have mY : Measurable (fun z : ℝ × (ℝ × Reports n) => z.2.1) :=
    measurable_fst.comp measurable_snd
  apply Measurable.ite _ (mf.comp (measurable_fst.prodMk mY)) measurable_const
  exact (measurableSet_lt measurable_fst mY).inter
    ((below_meas (measurable_snd.comp measurable_snd) measurable_fst (measurableSet_singleton r)).inter
    (below_meas (measurable_snd.comp measurable_snd) mY (measurableSet_singleton s)))

private theorem below_pivot_drop (u : Reports (n+1)) (i : Fin (n+1)) (a : ℝ) :
    below u a = (if u i < a then 1 else 0)+below (fun j => u (i.succAbove j)) a := by
  unfold below
  exact Fin.sum_univ_succAbove _ i

private theorem below_monotone (u : Reports n) : Monotone (below u) := by
  intro a b hab
  apply Finset.sum_le_sum
  intro i _
  by_cases h : u i < a
  · simp only [ite_eq_left h,ite_eq_left (h.trans_le hab),le_rfl]
  · simp only [ite_eq_right h]; exact Nat.zero_le _

def twoPivotDrop (i : Fin (n+2)) (j : Fin (n+1)) (u : Reports (n+2)) :
    ℝ × (ℝ × Reports n) :=
  (u i,(u (i.succAbove j),fun l => u (i.succAbove (j.succAbove l))))

private theorem twoPivotDrop_law (i : Fin (n+2)) (j : Fin (n+1)) :
    MeasurePreserving (twoPivotDrop i j) (uniformSample (n+2))
      (uniformCoin.prod (uniformCoin.prod (uniformSample n))) := by
  exact ((MeasurePreserving.id uniformCoin).prod (split j)).comp (split i)

private theorem twoPivotMark_rank (r s : Fin (n+2)) (hrs : r < s) (f : ℝ → ℝ → ℝ)
    (u : Reports (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) :
    twoPivotMark r.val (s.val-1) f (twoPivotDrop i j u) =
      if preceding u i = r.val ∧ preceding u (i.succAbove j) = s.val
        then f (u i) (u (i.succAbove j)) else 0 := by
  let x := u i
  let y := u (i.succAbove j)
  let v : Reports (n+1) := fun t => u (i.succAbove t)
  let w : Reports n := fun t => v (j.succAbove t)
  have hr : preceding u i = (if y < x then 1 else 0)+below w x := by
    rw [preceding,below_pivot_drop u i]
    simp only [lt_irrefl,ite_false,zero_add]
    exact below_pivot_drop v j x
  have hs : preceding u (i.succAbove j) = (if x < y then 1 else 0)+below w y := by
    rw [preceding,below_pivot_drop u i]
    congr 1
    rw [below_pivot_drop v j]
    simp [v,y,w]
  have hEq : x < y ∧ below w x = r.val ∧ below w y = s.val-1 ↔
      preceding u i = r.val ∧ preceding u (i.succAbove j) = s.val := by
    constructor
    · rintro ⟨h,hr',hs'⟩
      rw [hr,hs,ite_eq_right h.not_gt,ite_eq_left h,zero_add,hr',hs']
      omega
    · intro ⟨hr',hs'⟩
      have hxy : x < y := by
        by_contra! hyx
        have hb := below_monotone u hyx
        change preceding u (i.succAbove j) ≤ preceding u i at hb
        rw [hr',hs'] at hb
        exact (not_le_of_gt hrs) hb
      rw [hr,ite_eq_right hxy.not_gt,zero_add] at hr'
      rw [hs,ite_eq_left hxy] at hs'
      exact ⟨hxy,hr',by omega⟩
  change (if x < y ∧ below w x = r.val ∧ below w y = s.val-1 then f x y else 0) =
    (if preceding u i = r.val ∧ preceding u (i.succAbove j) = s.val then f x y else 0)
  simp only [hEq]

private theorem twoPivot_order_eq (r s : Fin (n+2)) (hrs : r < s) (f : ℝ → ℝ → ℝ)
    {u : Reports (n+2)} (hu : Function.Injective u) :
    f (order r u) (order s u) =
      ∑ i : Fin (n+2), ∑ j : Fin (n+1), twoPivotMark r.val (s.val-1) f (twoPivotDrop i j u) := by
  rw [order_read hu r (fun x => f x (order s u))]
  apply Finset.sum_congr rfl
  intro i _
  rw [order_read hu s (f (u i)),Fin.sum_univ_succAbove _ i]
  by_cases hi : preceding u i = r.val
  · have hne : r.val ≠ s.val := Nat.ne_of_lt hrs
    simp [hi,hne,twoPivotMark_rank r s hrs]
  · simp [hi,twoPivotMark_rank r s hrs]

theorem two_rank_integral (r s : Fin (n+2)) (hrs : r < s)
    {f : ℝ → ℝ → ℝ} (mf : Measurable (fun v : ℝ × ℝ => f v.1 v.2))
    {C : ℝ} (hC : ∀ a b, |f a b| ≤ C) :
    (∫ u, f (order r u) (order s u) ∂uniformSample (n+2)) =
      ((n:ℝ)+2)*((n:ℝ)+1)*
        (∫ z, twoPivotMark r.val (s.val-1) f z ∂uniformCoin.prod (uniformCoin.prod (uniformSample n))) := by
  let L := twoPivotMark (n := n) r.val (s.val-1) f
  have mL := twoPivotMark_meas (n := n) r.val (s.val-1) mf
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC 0 0)
  have hL (z : ℝ × (ℝ × Reports n)) : ‖L z‖ ≤ C := by
    rw [Real.norm_eq_abs]
    unfold L twoPivotMark
    split_ifs
    · exact hC _ _
    · simpa only [abs_zero] using hC0
  have hL' (i : Fin (n+2)) (j : Fin (n+1)) :
      Integrable (fun u => L (twoPivotDrop i j u)) (uniformSample (n+2)) :=
    Integrable.of_bound (mL.comp (twoPivotDrop_law i j).measurable).aestronglyMeasurable C
      (ae_of_all _ fun u => hL _)
  have he : (fun u => f (order r u) (order s u)) =ᵐ[uniformSample (n+2)]
      (fun u => ∑ i : Fin (n+2), ∑ j : Fin (n+1), L (twoPivotDrop i j u)) :=
    (distinct _).mono fun _ hu => twoPivot_order_eq r s hrs f hu
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hL' i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hL' _ j)]
  have h (i : Fin (n+2)) (j : Fin (n+1)) :
      (∫ u, L (twoPivotDrop i j u) ∂uniformSample (n+2)) =
        ∫ z, L z ∂uniformCoin.prod (uniformCoin.prod (uniformSample n)) :=
    (preserved_integral (twoPivotDrop_law i j) mL).symm
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  ring


theorem mirror_order_rev (u : Reports n) (i : Fin n) :
    order i (mirror u) = 1-order i.rev u := by
  let p := (Fin.revPerm : Equiv.Perm (Fin n)).trans (Tuple.sort u)
  have hM : Monotone (mirror u ∘ p) := by
    intro a b hab
    exact sub_le_sub_left (order_mono u (Fin.rev_anti hab)) 1
  have hSort := (Tuple.comp_sort_eq_comp_iff_monotone (f := mirror u) (σ := p)).mpr hM
  exact (congrFun hSort i).symm

def mirrorPivot (i : Fin n) (u : Reports n) : ℝ × ℝ :=
  (order i u,order i (mirror u))

theorem mirrorPivot_meas (i : Fin n) : Measurable (mirrorPivot i) :=
  (order_meas i).prodMk ((order_meas i).comp (mirror_law n).measurable)

theorem mirrorPivot_symmetric (i : Fin n) :
    ((uniformSample n).map (mirrorPivot i)).map Prod.swap = (uniformSample n).map (mirrorPivot i) := by
  have h : Prod.swap ∘ mirrorPivot i = mirrorPivot i ∘ mirror := by
    funext u
    have hM : mirror (mirror u) = u := by funext j; simp [mirror]
    simp only [Function.comp_apply,mirrorPivot,hM,Prod.swap_prod_mk]
  rw [Measure.map_map measurable_swap (mirrorPivot_meas i),h,
    ← Measure.map_map (mirrorPivot_meas i) (mirror_law n).measurable,(mirror_law n).map_eq]


def twoPivotGuard (r s : ℕ) (z : ℝ × (ℝ × Reports n)) : Prop :=
  z.1 < z.2.1 ∧ below z.2.2 z.1 = r ∧ below z.2.2 z.2.1 = s

instance (r s : ℕ) (z : ℝ × (ℝ × Reports n)) : Decidable (twoPivotGuard r s z) := by
  unfold twoPivotGuard
  infer_instance

theorem twoPivotGuard_meas (r s : ℕ) :
    MeasurableSet {z : ℝ × (ℝ × Reports n) | twoPivotGuard r s z} := by
  have mY : Measurable (fun z : ℝ × (ℝ × Reports n) => z.2.1) :=
    measurable_fst.comp measurable_snd
  exact (measurableSet_lt measurable_fst mY).inter
    ((below_meas (measurable_snd.comp measurable_snd) measurable_fst (measurableSet_singleton r)).inter
    (below_meas (measurable_snd.comp measurable_snd) mY (measurableSet_singleton s)))

def twoPivotTagged (r s : ℕ) (H : ℝ × (ℝ × Reports n) → ℝ) :
    ℝ × (ℝ × Reports n) → ℝ :=
  {z | twoPivotGuard r s z}.indicator H

private theorem twoPivotGuard_rank (r s : Fin (n+2)) (hrs : r < s)
    (u : Reports (n+2)) (i : Fin (n+2)) (j : Fin (n+1)) :
    twoPivotGuard r.val (s.val-1) (twoPivotDrop i j u) ↔
      preceding u i = r.val ∧ preceding u (i.succAbove j) = s.val := by
  have h := twoPivotMark_rank r s hrs (fun _ _ => 1) u i j
  change (if twoPivotGuard r.val (s.val-1) (twoPivotDrop i j u) then (1:ℝ) else 0) =
    (if preceding u i = r.val ∧ preceding u (i.succAbove j) = s.val then 1 else 0) at h
  by_cases hl : twoPivotGuard r.val (s.val-1) (twoPivotDrop i j u) <;>
    by_cases hr : preceding u i = r.val ∧ preceding u (i.succAbove j) = s.val <;> simp_all

theorem two_rank_tagged_integral (r s : Fin (n+2)) (hrs : r < s)
    {H : ℝ × (ℝ × Reports n) → ℝ} (mH : Measurable H) {C : ℝ} (hC : ∀ z, |H z| ≤ C)
    (F : Reports (n+2) → ℝ)
    (hF : ∀ u, Function.Injective u → ∀ i j,
      preceding u i = r.val → preceding u (i.succAbove j) = s.val → F u = H (twoPivotDrop i j u)) :
    (∫ u, F u ∂uniformSample (n+2)) =
      ((n:ℝ)+2)*((n:ℝ)+1)*
        (∫ z, twoPivotTagged r.val (s.val-1) H z ∂uniformCoin.prod (uniformCoin.prod (uniformSample n))) := by
  let L := twoPivotTagged r.val (s.val-1) H
  have mL : Measurable L := mH.indicator (twoPivotGuard_meas _ _)
  have hC0 : 0 ≤ C := (abs_nonneg _).trans (hC (0,0,fun _ => 0))
  have hL (z : ℝ × (ℝ × Reports n)) : ‖L z‖ ≤ C := by
    rw [Real.norm_eq_abs]
    unfold L twoPivotTagged indicator
    split_ifs
    · exact hC _
    · simpa only [abs_zero] using hC0
  have hL' (i : Fin (n+2)) (j : Fin (n+1)) :
      Integrable (fun u => L (twoPivotDrop i j u)) (uniformSample (n+2)) :=
    Integrable.of_bound (mL.comp (twoPivotDrop_law i j).measurable).aestronglyMeasurable C
      (ae_of_all _ fun u => hL _)
  have he : F =ᵐ[uniformSample (n+2)]
      (fun u => ∑ i : Fin (n+2), ∑ j : Fin (n+1), L (twoPivotDrop i j u)) := by
    filter_upwards [distinct (n+2)] with u hu
    calc
      _ = ∑ i : Fin (n+2), ∑ j : Fin (n+1), twoPivotMark r.val (s.val-1) (fun _ _ => F u)
          (twoPivotDrop i j u) := twoPivot_order_eq r s hrs _ hu
      _ = _ := by
        apply Finset.sum_congr rfl
        intro i _
        apply Finset.sum_congr rfl
        intro j _
        change (if twoPivotGuard r.val (s.val-1) (twoPivotDrop i j u) then F u else 0) =
          L (twoPivotDrop i j u)
        by_cases hc : twoPivotGuard r.val (s.val-1) (twoPivotDrop i j u)
        · have hp := (twoPivotGuard_rank r s hrs u i j).mp hc
          simpa only [ite_eq_left hc,L,twoPivotTagged,indicator_of_mem (show _ ∈ {z |
            twoPivotGuard r.val (s.val-1) z} from hc)] using hF u hu i j hp.1 hp.2
        · rw [ite_eq_right hc]
          exact (indicator_of_notMem (show _ ∉ {z | twoPivotGuard r.val (s.val-1) z} from hc) _).symm
  rw [integral_congr_ae he,integral_finsetSum _ (fun i _ =>
    integrable_finsetSum _ (fun j _ => hL' i j))]
  simp_rw [integral_finsetSum _ (fun j _ => hL' _ j)]
  have h (i : Fin (n+2)) (j : Fin (n+1)) :
      (∫ u, L (twoPivotDrop i j u) ∂uniformSample (n+2)) =
        ∫ z, L z ∂uniformCoin.prod (uniformCoin.prod (uniformSample n)) :=
    (preserved_integral (twoPivotDrop_law i j) mL).symm
  simp only [h,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_add,Nat.cast_ofNat]
  ring

end
end V8.RealModel.Ranks
