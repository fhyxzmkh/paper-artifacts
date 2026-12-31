import V8Math.PivotCountFactor
import V8Math.RankPivotKernel

open MeasureTheory ProbabilityTheory Filter Set
open scoped ENNReal
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace V8.RealModel.Ranks
noncomputable section

def rankConditionalTotal (k : ℕ) (f : ℝ → ℝ) (x : ℝ) :=
  if x ∈ Ioo (0:ℝ) 1 then f x+(k:ℝ)*lowerConditionalMean f x else 0

theorem rankConditionalTotal_meas (k : ℕ) {f : ℝ → ℝ} (mf : Measurable f) :
    Measurable (rankConditionalTotal k f) :=
  Measurable.ite measurableSet_Ioo (mf.add ((lowerConditionalMean_meas mf).const_mul _)) measurable_const

theorem rankConditionalTotal_bound (k : ℕ) {f : ℝ → ℝ} (mf : Measurable f)
    {C : ℝ} (hC : ∀ x, |f x| ≤ C) (x : ℝ) :
    |rankConditionalTotal k f x| ≤ (1+k:ℝ)*C := by
  have hC0 := (abs_nonneg _).trans (hC 0)
  by_cases hx : x ∈ Ioo (0:ℝ) 1
  · rw [rankConditionalTotal,ite_eq_left hx]
    calc
      _ ≤ |f x|+|(k:ℝ)*lowerConditionalMean f x| := abs_add_le .. 
      _ ≤ C+(k:ℝ)*C := by
        rw [abs_mul,abs_of_nonneg (show 0 ≤ (k:ℝ) from Nat.cast_nonneg k)]
        exact add_le_add (hC x) (mul_le_mul_of_nonneg_left
          (lowerConditionalMean_bound (Ioo_subset_Ioc_self hx) mf hC) (Nat.cast_nonneg _))
      _ = _ := by ring
  · rw [rankConditionalTotal,ite_eq_right hx,abs_zero]
    positivity

theorem rank_totals_conditional_product {n : ℕ} (r : Fin (n+2)) (hrs : r < r.rev)
    {f g : ℝ → ℝ} (mf : Measurable f) (mg : Measurable g)
    {C : ℝ} (hf : ∀ x, |f x| ≤ C) (hg : ∀ x, |g x| ≤ C)
    {W : ℝ → ℝ → ℝ} (mW : Measurable (fun z : ℝ×ℝ => W z.1 z.2))
    {D : ℝ} (hW : ∀ x y, |W x y| ≤ D) :
    (∫ u, W (order r u) (order r.rev u)*
      (total (r.val+1) f u*total (r.val+1) g (mirror u)) ∂uniformSample (n+2)) =
    ∫ u, W (order r u) (order r.rev u)*
      (rankConditionalTotal r.val f (order r u)*
        rankConditionalTotal r.val g (order r (mirror u))) ∂uniformSample (n+2) := by
  let a := r.val
  let b := r.rev.val-1
  have hb : b = n-a := by unfold b a; simp [Fin.val_rev]; omega
  have hc : n-b = a := by unfold a at hb ⊢; omega
  let F (x : ℝ) (z : Reports n) := f x+belowProfileSum f x z
  let G (y : ℝ) (z : Reports n) := g (1-y)+aboveMirrorProfileSum g y z
  let H (w : ℝ × (ℝ × Reports n)) := W w.1 w.2.1*(F w.1 w.2.2*G w.2.1 w.2.2)
  let h (x y : ℝ) :=
    W x y*(rankConditionalTotal a f x*rankConditionalTotal a g (1-y))
  have hC0 := (abs_nonneg _).trans (hf 0)
  have hD0 := (abs_nonneg _).trans (hW 0 0)
  have mF : Measurable (fun w : ℝ × (ℝ × Reports n) => F w.1 w.2.2) := by
    have hi (i : Fin n) : Measurable (fun w : ℝ × (ℝ × Reports n) =>
        if w.2.2 i < w.1 then f (w.2.2 i) else 0) := by
      let z : ℝ × (ℝ × Reports n) → ℝ := fun w => w.2.2 i
      have mz : Measurable z := (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
      exact Measurable.ite (measurableSet_lt mz measurable_fst) (mf.comp mz) measurable_const
    exact (mf.comp measurable_fst).add (Finset.measurable_sum Finset.univ fun i _ => hi i)
  have mG : Measurable (fun w : ℝ × (ℝ × Reports n) => G w.2.1 w.2.2) := by
    let y : ℝ × (ℝ × Reports n) → ℝ := fun w => w.2.1
    have my : Measurable y := measurable_fst.comp measurable_snd
    have hi (i : Fin n) : Measurable (fun w : ℝ × (ℝ × Reports n) =>
        if w.2.1 < w.2.2 i then g (1-w.2.2 i) else 0) := by
      let z : ℝ × (ℝ × Reports n) → ℝ := fun w => w.2.2 i
      have mz : Measurable z := (measurable_pi_apply i).comp (measurable_snd.comp measurable_snd)
      exact Measurable.ite (measurableSet_lt my mz) (mg.comp (measurable_const.sub mz)) measurable_const
    exact (mg.comp (measurable_const.sub my)).add (Finset.measurable_sum Finset.univ fun i _ => hi i)
  have mH : Measurable H := (mW.comp (measurable_fst.prodMk (measurable_fst.comp measurable_snd))).mul (mF.mul mG)
  have mH' : Measurable (fun z : ℝ × ℝ => h z.1 z.2) :=
    mW.mul (((rankConditionalTotal_meas a mf).comp measurable_fst).mul
      ((rankConditionalTotal_meas a mg).comp (measurable_const.sub measurable_snd)))
  have hsum (q : ℝ → ℝ) (hq : ∀ x, |q x| ≤ C) (z : Reports n) (p : Fin n → Prop)
      [DecidablePred p] :
      |∑ i, if p i then q (z i) else 0| ≤ (n:ℝ)*C := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc
      _ ≤ ∑ _ : Fin n, C := Finset.sum_le_sum fun i _ => by
        split_ifs
        · exact hq _
        · simpa only [abs_zero] using hC0
      _ = _ := by simp
  have hF0 (x : ℝ) (z : Reports n) : |F x z| ≤ (1+n:ℝ)*C := by
    unfold F belowProfileSum
    exact (abs_add_le _ _).trans ((add_le_add (hf x) (hsum f hf z _)).trans_eq (by ring))
  have hG0 (y : ℝ) (z : Reports n) : |G y z| ≤ (1+n:ℝ)*C := by
    unfold G aboveMirrorProfileSum
    exact (abs_add_le _ _).trans ((add_le_add (hg (1-y)) (hsum (fun t => g (1-t)) (fun _ => hg _) z _)).trans_eq (by ring))
  have hbound (z : ℝ × (ℝ × Reports n)) : |H z| ≤ D*(((1+n:ℝ)*C)*((1+n:ℝ)*C)) := by
    dsimp only [H]
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hW _ _) (mul_le_mul (hF0 _ _) (hG0 _ _) (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD0
  have hbound' (x y : ℝ) : |h x y| ≤ D*(((1+a:ℝ)*C)*((1+a:ℝ)*C)) := by
    dsimp only [h]
    rw [abs_mul,abs_mul]
    exact mul_le_mul (hW _ _) (mul_le_mul (rankConditionalTotal_bound _ mf hf _)
      (rankConditionalTotal_bound _ mg hg _) (abs_nonneg _) (by positivity))
      (mul_nonneg (abs_nonneg _) (abs_nonneg _)) hD0
  have h1 := two_rank_tagged_integral r r.rev hrs mH hbound
    (fun u => W (order r u) (order r.rev u)*(total (r.val+1) f u*total (r.val+1) g (mirror u)))
    (fun u hu i j hi hj => by
      obtain ⟨hF,hG⟩ := two_pivot_rank_totals r hrs hu hi hj f g
      rw [hF,hG]
      unfold H F G
      simp only [twoPivotDrop,coordinate_eq_order_of_preceding hu r i hi,
        coordinate_eq_order_of_preceding hu r.rev (i.succAbove j) hj])
  simp_rw [mirror_order_rev] 
  change (∫ u, W (order r u) (order r.rev u)*
      (total (r.val+1) f u*total (r.val+1) g (mirror u)) ∂uniformSample (n+2)) =
    ∫ u, h (order r u) (order r.rev u) ∂uniformSample (n+2)
  rw [h1,two_rank_density_integral r r.rev hrs mH' hbound']
  congr 1
  let L := twoPivotTagged a b H
  have mL : Measurable L := mH.indicator (twoPivotGuard_meas _ _)
  have hL (w : ℝ × (ℝ × Reports n)) : ‖L w‖ ≤ D*(((1+n:ℝ)*C)*((1+n:ℝ)*C)) := by
    rw [Real.norm_eq_abs]
    unfold L twoPivotTagged indicator
    split_ifs
    · exact hbound _
    · rw [abs_zero]; positivity
  have hI : Integrable L (uniformCoin.prod (uniformCoin.prod (uniformSample n))) :=
    Integrable.of_bound mL.aestronglyMeasurable _ (ae_of_all _ hL)
  change (∫ z, L z ∂uniformCoin.prod (uniformCoin.prod (uniformSample n))) = _
  rw [integral_prod _ hI]
  apply integral_congr_ae
  filter_upwards [coin_interior] with x hx
  have hIx : Integrable (fun z => L (x,z)) (uniformCoin.prod (uniformSample n)) :=
    Integrable.of_bound (mL.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable _
      (ae_of_all _ fun z => hL _)
  rw [integral_prod _ hIx]
  apply integral_congr_ae
  filter_upwards [coin_interior] with y hy
  by_cases hxy : x < y
  · let E : Set (Reports n) := {u | below u x = a ∧ below u y = b}
    have hE : MeasurableSet E :=
      (below_meas measurable_id measurable_const (measurableSet_singleton a)).inter
        (below_meas measurable_id measurable_const (measurableSet_singleton b))
    have he (u : Reports n) : L (x,y,u) =
        W x y*E.indicator (fun u => (f x+belowProfileSum f x u)*(g (1-y)+aboveMirrorProfileSum g y u)) u := by
      simp only [L,twoPivotTagged,twoPivotGuard,indicator,hxy,true_and,H,F,G,E,mem_ofPred_eq]
      split_ifs <;> ring
    simp_rw [he]
    rw [integral_const_mul,integral_indicator hE,two_count_factor hx hxy hy.2 a b (f x) (g (1-y)) mf mg hf hg,hc]
    change W x y*((uniformSample n).real {u | below u x = a ∧ below u y = b}*
        (f x+(a:ℝ)*lowerConditionalMean f x)*(g (1-y)+(a:ℝ)*lowerConditionalMean g (1-y))) = _
    rw [two_count_mass hx.1.le hxy.le hy.2.le,jointPivotDensity,ite_eq_left hxy]
    simp only [h,rankConditionalTotal,ite_eq_left hx,
      ite_eq_left (complement_inside hy)]
    ring
  · simp [L,twoPivotTagged,twoPivotGuard,hxy,jointPivotDensity]

end
end V8.RealModel.Ranks
