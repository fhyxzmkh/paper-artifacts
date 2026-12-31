import V8Math.ScreenRoundCounts
import V8Math.ScreenRoundCost

open MeasureTheory ProbabilityTheory Set Filter
set_option autoImplicit false
set_option maxHeartbeats 520000

namespace V8.RealModel.ScreenGrid
noncomputable section

private theorem frozenLoss_meas {α : Type*} [MeasurableSpace α] (ρ c a : ℝ)
    {f : α → ℝ} (mf : Measurable f) : Measurable (fun z => frozenLoss ρ c a (f z)) :=
  (((mf.sub_const a).pow_const 2).add (((mf.sub_const c).pow_const 2).const_mul ρ)).div_const 4

private theorem frozenLoss_abs_le {ρ c a u : ℝ} (hρ : 0 ≤ ρ)
    (hc : c ∈ Icc (0:ℝ) 8) (ha : a ∈ Icc (0:ℝ) 8) (hu : u ∈ Icc (0:ℝ) 8) :
    |frozenLoss ρ c a u| ≤ 16*(1+ρ) := by
  have h₁ : |u-a| ≤ 8 := abs_le.mpr ⟨by linarith only [ha.2,hu.1],by linarith only [ha.1,hu.2]⟩
  have h₂ : |u-c| ≤ 8 := abs_le.mpr ⟨by linarith only [hc.2,hu.1],by linarith only [hc.1,hu.2]⟩
  have h₁' := pow_le_pow_left₀ (abs_nonneg _) h₁ 2
  have h₂' := pow_le_pow_left₀ (abs_nonneg _) h₂ 2
  rw [sq_abs] at h₁' h₂'
  unfold frozenLoss
  rw [abs_of_nonneg (by positivity)]
  linarith only [h₁',mul_le_mul_of_nonneg_left h₂' hρ]

theorem integral_grid_frozen_rounding {n k : ℕ} {ρ center other a b t gap : ℝ}
    (hρ : 0 ≤ ρ) (hc : center ∈ Icc (0:ℝ) 8) (ho : other ∈ Icc (0:ℝ) 8)
    (ha : a ∈ Icc (0:ℝ) 1) (hb : b ∈ Icc (0:ℝ) 1) (hab : a < b) (ht : t ∈ Icc a b) (hg : 0 ≤ gap)
    {L M H : Reports (n+1) → ℝ} (mL : Measurable L) (mM : Measurable M) (mH : Measurable H)
    (hL : ∀ u, L u ∈ Icc (0:ℝ) 8) (hM : ∀ u, M u ∈ Icc (0:ℝ) 8) (hH : ∀ u, H u ∈ Icc (0:ℝ) 8)
    (hHigh : ∀ u, H u = L u+gap*cappedCellCount k a b u)
    (hMid : ∀ u, M u = L u+gap*min (cellCount a t u) (cappedCellCount k a b u))
    (hStableL : ∀ (i : Fin (n+1)) (u : Reports n) {x : ℝ}, x ∈ Ico a b →
      L (i.insertNth x u) = L (i.insertNth a u))
    (hStableH : ∀ (i : Fin (n+1)) (u : Reports n) {x : ℝ}, x ∈ Ico a b →
      H (i.insertNth x u) = H (i.insertNth a u)) :
    let P := uniformSample (n+1)
    let p := (t-a)/(b-a)
    (∫ u, frozenLoss ρ center other (M u) ∂P) ≤
      (1-p)*(∫ u, frozenLoss ρ center other (L u) ∂P)+
        p*(∫ u, frozenLoss ρ center other (H u) ∂P)+
          (1+ρ)*gap*((n+1:ℝ)*(b-a))^2/2 := by
  let P := uniformSample (n+1)
  let p := (t-a)/(b-a)
  let R := cellCount (n := n+1) a b
  let X := cellCount (n := n+1) a t
  let Y := cellCount (n := n+1) t b
  let FL (u : Reports (n+1)) := frozenLoss ρ center other (L u)
  let FM (u : Reports (n+1)) := frozenLoss ρ center other (M u)
  let FH (u : Reports (n+1)) := frozenLoss ρ center other (H u)
  let W (u : Reports (n+1)) := (FH u-FL u)/R u
  let C := 16*(1+ρ)
  have hC : 0 ≤ C := by unfold C; positivity
  have mR := cellCount_meas (n := n+1) a b
  have mX := cellCount_meas (n := n+1) a t
  have mY := cellCount_meas (n := n+1) t b
  have mFL : Measurable FL := frozenLoss_meas ρ center other mL
  have mFM : Measurable FM := frozenLoss_meas ρ center other mM
  have mFH : Measurable FH := frozenLoss_meas ρ center other mH
  have mW : Measurable W := (mFH.sub mFL).div mR
  have hFL (u : Reports (n+1)) : |FL u| ≤ C := frozenLoss_abs_le hρ hc ho (hL u)
  have hFM (u : Reports (n+1)) : |FM u| ≤ C := frozenLoss_abs_le hρ hc ho (hM u)
  have hFH (u : Reports (n+1)) : |FH u| ≤ C := frozenLoss_abs_le hρ hc ho (hH u)
  have hW (u : Reports (n+1)) : |W u| ≤ 2*C := by
    have hRn := (cellCount_mem a b u).1
    by_cases hR₀ : R u = 0
    · simp [W,hR₀,hC]
    have hR' : 0 < R u := lt_of_le_of_ne hRn (Ne.symm hR₀)
    unfold W
    rw [abs_div,abs_of_nonneg hRn]
    apply (div_le_iff₀ hR').2
    have hn : |FH u-FL u| ≤ 2*C := by
      rw [sub_eq_add_neg]
      linarith only [abs_add_le (FH u) (-FL u),abs_neg (FL u),hFL u,hFH u]
    exact hn.trans (by
      have hOne := cellCount_one_le hR'
      nlinarith only [mul_le_mul_of_nonneg_left hOne hC])
  have hStableW (i : Fin (n+1)) (u : Reports n) {x : ℝ} (hx : x ∈ Ico a b) :
      W (i.insertNth x u) = W (i.insertNth a u) := by
    unfold W FH FL R
    rw [hStableL i u hx,hStableH i u hx,cellCount_insert_invariant hab i u hx]
  have hRW (u : Reports (n+1)) : R u*W u = FH u-FL u := by
    by_cases hR₀ : R u = 0
    · have hS₀ : cappedCellCount k a b u = 0 :=
        le_antisymm ((cappedCellCount_le_cellCount hab.le u).trans_eq hR₀)
          (cappedCellCount_nonneg hab.le u)
      have he : H u = L u := by simp [hHigh u,hS₀]
      simp [hR₀,FL,FH,he]
    · simp only [W]
      rw [← mul_div_assoc,mul_div_cancel_left₀ _ hR₀]
  have iB {f : Reports (n+1) → ℝ} (mf : Measurable f) (hf : ∀ u, |f u| ≤ C) : Integrable f P :=
    Integrable.of_bound mf.aestronglyMeasurable C (ae_of_all _ fun u => by rw [Real.norm_eq_abs]; exact hf u)
  have iFL := iB mFL hFL
  have iFM := iB mFM hFM
  have iFH := iB mFH hFH
  have iXW : Integrable (fun u => X u*W u) P := Integrable.of_bound
    (mX.mul mW).aestronglyMeasurable ((n+1:ℝ)*(2*C)) (ae_of_all _ fun u => by
      have h := cellCount_mem a t u
      rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg h.1]
      exact mul_le_mul (by simpa only [Nat.cast_add,Nat.cast_one] using h.2) (hW u) (abs_nonneg _) (by positivity))
  have iXY : Integrable (fun u => X u*Y u) P := Integrable.of_bound
    (mX.mul mY).aestronglyMeasurable (((n+1:ℕ):ℝ)^2) (ae_of_all _ fun u => by
      have h := cellCount_mem a t u
      have h' := cellCount_mem t b u
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg h.1 h'.1),pow_two]
      exact mul_le_mul h.2 h'.2 h'.1 (by positivity))
  have hDist : (∫ u, X u*W u ∂P) = p*((∫ u, FH u ∂P)-(∫ u, FL u ∂P)) := by
    have h := cellCount_weight_distribution hab ha hb ht mW hW hStableW
    change (∫ u, X u*W u ∂P) = p*(∫ u, R u*W u ∂P) at h
    simp_rw [hRW] at h
    rwa [integral_sub iFH iFL] at h
  have hxy : (∫ u, X u*Y u ∂P) ≤ ((n+1:ℝ)*(b-a))^2/4 := by
    simpa only [Nat.cast_add,Nat.cast_one] using cellCount_product_le (n := n+1) ha hb ht
  have hPoint (u : Reports (n+1)) :
      FM u ≤ FL u+X u*W u+(2*(1+ρ)*gap)*(X u*Y u) := by
    have hRn := (cellCount_mem a b u).1
    have hXn := (cellCount_mem a t u).1
    have hYn := (cellCount_mem t b u).1
    have e := cellCount_add ht.1 ht.2 u
    change X u+Y u = R u at e
    have hXr : X u ≤ R u := by linarith only [e,hYn]
    have hS := cappedCellCount_nonneg (n := n+1) (k := k) hab.le u
    have hSR := cappedCellCount_le_cellCount (n := n+1) (k := k) hab.le u
    by_cases hR₀ : R u = 0
    · have hX₀ : X u = 0 := le_antisymm (hXr.trans_eq hR₀) hXn
      have hM' : M u = L u := by
        have hZero : cellCount a t u = 0 := hX₀
        simp only [hMid u,hZero,min_eq_left hS,mul_zero,add_zero]
      simp [FM,FL,hM',hX₀]
    · have hR' : 0 < R u := lt_of_le_of_ne hRn (Ne.symm hR₀)
      have hI := cut_cell_frozen_rounding hρ hc ho hR'
        ⟨hXn,hXr⟩ ⟨hS,hSR⟩ hg (hL u).1
        (show L u+gap*cappedCellCount k a b u ≤ 8 by rw [← hHigh u]; exact (hH u).2)
      have hDiff := cellCount_ratio_error ht.1 ht.2 u
      change X u*(R u-X u)/R u ≤ X u*Y u/2 at hDiff
      rw [← hHigh u,← hMid u] at hI
      have hh := mul_le_mul_of_nonneg_left hDiff
        (show 0 ≤ 4*(1+ρ)*gap from by positivity)
      change FM u ≤ (1-X u/R u)*FL u+X u/R u*FH u+4*(1+ρ)*gap*(X u*(R u-X u)/R u) at hI
      have he : (1-X u/R u)*FL u+X u/R u*FH u = FL u+X u*W u := by unfold W; ring
      rw [he] at hI
      linarith only [hI,hh]
  have h : (∫ u, FM u ∂P) ≤ ∫ u, FL u+X u*W u+(2*(1+ρ)*gap)*(X u*Y u) ∂P :=
    integral_mono iFM ((iFL.add iXW).add (iXY.const_mul _)) hPoint
  let J (u : Reports (n+1)) := FL u+X u*W u
  let K (u : Reports (n+1)) := (2*(1+ρ)*gap)*(X u*Y u)
  have iJ : Integrable J P := iFL.add iXW
  have iK : Integrable K P := iXY.const_mul _
  have eJ : (∫ u, J u ∂P) = (∫ u, FL u ∂P)+(∫ u, X u*W u ∂P) := integral_add iFL iXW
  have eK : (∫ u, K u ∂P) = (2*(1+ρ)*gap)*(∫ u, X u*Y u ∂P) := integral_const_mul _ _
  change (∫ u, FM u ∂P) ≤ ∫ u, J u+K u ∂P at h
  rw [integral_add iJ iK,eJ,eK,hDist] at h
  have hErr := mul_le_mul_of_nonneg_left hxy (show 0 ≤ 2*(1+ρ)*gap by positivity)
  change (∫ u, FM u ∂P) ≤ (1-p)*(∫ u, FL u ∂P)+p*(∫ u, FH u ∂P)+
    (1+ρ)*gap*((n+1:ℝ)*(b-a))^2/2
  linarith only [h,hErr]

end
end V8.RealModel.ScreenGrid
