import V8Math.ScreenRoundWeight
import V8Math.ScreenGridAverage

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 430000

namespace V8.RealModel.ScreenGrid
noncomputable section

theorem cellCount_natural {n : ℕ} (a b : ℝ) (u : Reports n) :
    ∃ c : ℕ, cellCount a b u = c := by
  refine ⟨∑ i : Fin n, if u i ∈ Ico a b then (1:ℕ) else 0,?_⟩
  unfold cellCount cellHit
  simp only [Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

theorem cellCount_one_le {n : ℕ} {a b : ℝ} {u : Reports n}
    (ht : 0 < cellCount a b u) : 1 ≤ cellCount a b u := by
  obtain ⟨c,hc⟩ := cellCount_natural a b u
  rw [hc] at ht ⊢
  exact_mod_cast Nat.succ_le_of_lt (by exact_mod_cast ht : 0 < c)

theorem cellCount_insert_invariant {n : ℕ} {a b : ℝ} (hab : a < b)
    (i : Fin (n+1)) (v : Reports n) {x : ℝ} (hx : x ∈ Ico a b) :
    cellCount a b (i.insertNth x v) = cellCount a b (i.insertNth a v) := by
  have ha : a ∈ Ico a b := ⟨le_rfl,hab⟩
  simp only [cellCount,Fin.sum_univ_succAbove _ i,cellHit,Fin.insertNth_apply_same,
    Fin.insertNth_apply_succAbove,ite_eq_left hx,ite_eq_left ha]

theorem cappedCellCount_of_subcell {n k : ℕ} {a b t : ℝ}
    (hat : a ≤ t) (htb : t ≤ b) (u : Reports n) :
    cappedCellCount k a t u = min (cellCount a t u) (cappedCellCount k a b u) := by
  have h₁ := count_in_cell hat u
  have h₂ := count_in_cell htb u
  change ((Ranks.below u t:ℕ):ℝ)-(Ranks.below u a:ℕ) = cellCount a t u at h₁
  change ((Ranks.below u b:ℕ):ℝ)-(Ranks.below u t:ℕ) = cellCount t b u at h₂
  have htA : Ranks.below u a ≤ Ranks.below u t := by
    exact_mod_cast sub_nonneg.mp ((cellCount_mem a t u).1.trans_eq h₁.symm)
  have hbT : Ranks.below u t ≤ Ranks.below u b := by
    exact_mod_cast sub_nonneg.mp ((cellCount_mem t b u).1.trans_eq h₂.symm)
  unfold cappedCellCount
  rw [← h₁]
  by_cases hc : k ≤ Ranks.below u a
  · simp only [min_eq_left hc,min_eq_left (hc.trans htA),min_eq_left (hc.trans (htA.trans hbT)),
      sub_self]
    exact (min_eq_right (sub_nonneg.mpr (show (Ranks.below u a:ℝ) ≤ (Ranks.below u t:ℝ) by exact_mod_cast htA))).symm
  rw [min_eq_right (le_of_not_ge hc)]
  by_cases hq : k ≤ Ranks.below u t
  · rw [min_eq_left hq,min_eq_left (hq.trans hbT),
      min_eq_right (sub_le_sub_right (by exact_mod_cast hq) _)]
  rw [min_eq_right (le_of_not_ge hq),
    min_eq_left (sub_le_sub_right (by exact_mod_cast le_min (le_of_not_ge hq) hbT) _)]

theorem cappedCellCount_nonneg {n k : ℕ} {a b : ℝ} (hab : a ≤ b) (u : Reports n) :
    0 ≤ cappedCellCount k a b u := by
  have hh := count_in_cell hab u
  change ((Ranks.below u b:ℕ):ℝ)-(Ranks.below u a:ℕ) = cellCount a b u at hh
  have hh' : Ranks.below u a ≤ Ranks.below u b := by
    exact_mod_cast sub_nonneg.mp ((cellCount_mem a b u).1.trans_eq hh.symm)
  unfold cappedCellCount
  exact sub_nonneg.mpr (by exact_mod_cast min_le_min (le_refl k) hh')

theorem cappedCellCount_le_cellCount {n k : ℕ} {a b : ℝ} (hab : a ≤ b) (u : Reports n) :
    cappedCellCount k a b u ≤ cellCount a b u := by
  rw [cappedCellCount_of_subcell hab le_rfl]
  exact min_le_left _ _

theorem cellCount_product_le {n : ℕ} {a t b : ℝ} (ha : a ∈ Icc (0:ℝ) 1)
    (hb : b ∈ Icc (0:ℝ) 1) (ht : t ∈ Icc a b) :
    (∫ u, cellCount a t u*cellCount t b u ∂uniformSample n) ≤ ((n:ℝ)*(b-a))^2/4 := by
  let P := uniformSample n
  let F (i : Fin n) (u : Reports n) := cellHit a t (u i)
  let G (i : Fin n) (u : Reports n) := cellHit t b (u i)
  have ht' : t ∈ Icc (0:ℝ) 1 := ⟨ha.1.trans ht.1,ht.2.trans hb.2⟩
  have mF (i : Fin n) : Measurable (F i) := (cellHit_meas _ _).comp (measurable_pi_apply i)
  have mG (i : Fin n) : Measurable (G i) := (cellHit_meas _ _).comp (measurable_pi_apply i)
  have hI (i j : Fin n) : Integrable (fun u => F i u*G j u) P :=
    Integrable.of_bound ((mF i).mul (mG j)).aestronglyMeasurable 1 (ae_of_all _ fun u => by
      rw [Real.norm_of_nonneg (mul_nonneg (cellHit_mem _ _ _).1 (cellHit_mem _ _ _).1)]
      exact (mul_le_mul_of_nonneg_right (cellHit_mem _ _ _).2 (cellHit_mem _ _ _).1).trans
        (by simpa only [one_mul] using (cellHit_mem _ _ _).2))
  have hI' (i : Fin n) : Integrable (fun u => ∑ j, F i u*G j u) P :=
    integrable_finsetSum _ fun j _ => hI i j
  have eF (i : Fin n) : (∫ u, F i u ∂P) = t-a :=
    (preserved_integral (Ranks.coordinate i) (cellHit_meas _ _)).symm.trans (coin_cellHit_mean ha ht' ht.1)
  have eG (i : Fin n) : (∫ u, G i u ∂P) = b-t :=
    (preserved_integral (Ranks.coordinate i) (cellHit_meas _ _)).symm.trans (coin_cellHit_mean ht' hb ht.2)
  have hI₀ := iIndepFun_pi (μ := fun _ : Fin n => uniformCoin) (X := fun _ => id)
    (fun _ => measurable_id.aemeasurable)
  have hone (i j : Fin n) : (∫ u, F i u*G j u ∂P) ≤ (t-a)*(b-t) := by
    by_cases hij : i = j
    · subst j
      have h (u : Reports n) : F i u*G i u = 0 := by
        by_cases he : u i ∈ Ico a t
        · have hn : u i ∉ Ico t b := fun hu => he.2.not_ge hu.1
          simp only [F,G,cellHit,ite_eq_right hn,mul_zero]
        · simp only [F,cellHit,ite_eq_right he,zero_mul]
      simp_rw [h,integral_zero]
      exact mul_nonneg (sub_nonneg.mpr ht.1) (sub_nonneg.mpr ht.2)
    · have hi : IndepFun (F i) (G j) P := (hI₀.indepFun hij).comp (cellHit_meas _ _) (cellHit_meas _ _)
      rw [hi.integral_fun_mul_eq_mul_integral (mF i).aestronglyMeasurable (mG j).aestronglyMeasurable,eF,eG]
  change (∫ u, (∑ i, F i u)*(∑ j, G j u) ∂P) ≤ _
  simp_rw [Finset.sum_mul,Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => hI' i)]
  simp_rw [integral_finsetSum _ (fun j _ => hI _ j)]
  calc
    _ ≤ ∑ _i : Fin n, ∑ _j : Fin n, (t-a)*(b-t) := Finset.sum_le_sum fun i _ =>
      Finset.sum_le_sum fun j _ => hone i j
    _ = (n:ℝ)^2*((t-a)*(b-t)) := by simp; ring
    _ ≤ _ := by
      have hquad : (t-a)*(b-t) ≤ (b-a)^2/4 := by
        nlinarith only [sq_nonneg (2*t-a-b)]
      nlinarith only [mul_le_mul_of_nonneg_left hquad (sq_nonneg (n:ℝ))]

theorem cellCount_ratio_error {n : ℕ} {a t b : ℝ} (hat : a ≤ t) (htb : t ≤ b)
    (u : Reports n) :
    cellCount a t u*(cellCount a b u-cellCount a t u)/cellCount a b u ≤
      cellCount a t u*cellCount t b u/2 := by
  let X := cellCount a t u
  let Y := cellCount t b u
  have he : X+Y = cellCount a b u := cellCount_add hat htb u
  rw [← he,show X+Y-X = Y by ring]
  change X*Y/(X+Y) ≤ X*Y/2
  by_cases hx : X = 0
  · rw [hx,zero_mul,zero_div,zero_div]
  by_cases hy : Y = 0
  · rw [hy,mul_zero,zero_div,zero_div]
  have hx' : 0 < X := lt_of_le_of_ne (cellCount_mem a t u).1 (Ne.symm hx)
  have hy' : 0 < Y := lt_of_le_of_ne (cellCount_mem t b u).1 (Ne.symm hy)
  have htwo : 2 ≤ X+Y := by
    linarith only [cellCount_one_le hx',cellCount_one_le hy']
  exact div_le_div_of_nonneg_left (mul_nonneg hx'.le hy'.le) (by norm_num) htwo

end
end V8.RealModel.ScreenGrid
