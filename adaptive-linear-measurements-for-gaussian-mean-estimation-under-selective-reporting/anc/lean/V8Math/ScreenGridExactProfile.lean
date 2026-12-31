import V8Math.ScreenGridExactFold
import V8Math.ScreenCutMomentBridge
import V8Math.ScreenCutCellAverage

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 500000

namespace V8.RealModel.ScreenGrid
noncomputable section

def actualGridProfile (N : ℕ) : ℕ → List ℕ → ℝ → ℝ
  | _, [], _ => 0
  | i, v::vs, x =>
    ((v:ℝ)/10^6)*cellHit (gridArgument N i) (gridArgument N (i+1)) x+actualGridProfile N (i+1) vs x

theorem actualGridProfile_eq_gridProfile (N i : ℕ) (vs : List ℕ) :
    actualGridProfile N i vs = gridProfile
      (fun j : Fin vs.length => gridArgument N (i+j.val))
      (fun j : Fin vs.length => gridArgument N (i+j.val+1))
      (fun j : Fin vs.length => (vs.get j:ℝ)/10^6) := by
  induction vs generalizing i with
  | nil =>
    funext x
    simp [actualGridProfile,gridProfile]
  | cons v vs ih =>
    funext x
    rw [actualGridProfile,congrFun (ih (i+1)) x]
    unfold gridProfile
    simp only [List.length_cons,Fin.sum_univ_succ,Fin.val_zero,Fin.val_succ,Nat.add_zero,
      List.get_cons_zero,cellHit]
    congr 1
    apply Finset.sum_congr rfl
    intro j _
    have he : i+1+j.val = i+(j.val+1) := by omega
    simp only [he,List.get_cons_succ']

theorem actualGridProfile_average (N k i : ℕ) (hk : 0 < k) (vs : List ℕ) (u : Reports N) :
    Ranks.average k (actualGridProfile N i vs) u =
      actualGridRawTotal N k i vs u/((k:ℝ)*10^6) := by
  induction vs generalizing i with
  | nil => simp [actualGridProfile,actualGridRawTotal,Ranks.average,Ranks.total]
  | cons v vs ih =>
    let a := gridArgument N i
    let b := gridArgument N (i+1)
    have hab : a ≤ b := gridArgument_mono N i.le_succ
    have hf : actualGridProfile N i (v::vs) = (fun x =>
        ((v:ℝ)/10^6)*cellHit a b x+actualGridProfile N (i+1) vs x) := rfl
    rw [hf,Ranks.average_add,Ranks.average_smul,average_cellHit k hab,ih (i+1)]
    change ((v:ℝ)/10^6)*(cappedCellCount k a b u/k)+
        actualGridRawTotal N k (i+1) vs u/((k:ℝ)*10^6) =
      ((v:ℝ)*cappedCellCount k a b u+actualGridRawTotal N k (i+1) vs u)/((k:ℝ)*10^6)
    have hk' : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
    field_simp [hk']

theorem actualGridProfile_mean (N k i : ℕ) (hk : 0 < k) (vs : List ℕ) :
    (∫ u, Ranks.average k (actualGridProfile N i vs) u ∂uniformSample N) =
      scaledMean k (actualGridAggregate N k i vs) := by
  simp_rw [actualGridProfile_average N k i hk vs]
  rw [integral_div,scaledMean,actualGridAggregate_mean]
  unfold roundedMeanDenominator
  push_cast
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hS : (momentScale:ℝ) ≠ 0 := by norm_num [momentScale]
  field_simp [hK,hS]
  norm_num

theorem actualGridProfile_second {n k i : ℕ} (hk : 0 < k) (vs : List ℕ)
    (hB : cellMassNumerator (i+vs.length) ≤ cellMassDenominator (n+1)) :
    (∫ u, (Ranks.average k (actualGridProfile (n+1) i vs) u)^2 ∂uniformSample (n+1)) =
      scaledSecond k (actualGridAggregate (n+1) k i vs) := by
  simp_rw [actualGridProfile_average (n+1) k i hk vs,div_pow]
  rw [integral_div,scaledSecond,actualGridAggregate_second hk vs hB]
  have hK : (k:ℝ) ≠ 0 := by exact_mod_cast hk.ne'
  have hG : (gridDenominator:ℝ) ≠ 0 := by exact_mod_cast (show gridDenominator ≠ 0 by decide)
  have hS : (momentScale:ℝ) ≠ 0 := by norm_num [momentScale]
  field_simp [hK,hG,hS]

theorem actualGridProfile_pairRisk {n k i : ℕ} (hk : 0 < k) (vs ws : List ℕ) (ρ : ℝ)
    (hV : cellMassNumerator (i+vs.length) ≤ cellMassDenominator (n+1))
    (hW : cellMassNumerator (i+ws.length) ≤ cellMassDenominator (n+1)) :
    let x := actualGridAggregate (n+1) k i vs
    let y := actualGridAggregate (n+1) k i ws
    pairRankRisk (n+1) k ρ (actualGridProfile (n+1) i vs) (actualGridProfile (n+1) i ws) =
      pairRiskFormula ρ (scaledMean k x) (scaledMean k y) (scaledSecond k x) (scaledSecond k y) := by
  dsimp only
  unfold pairRankRisk
  rw [actualGridProfile_mean (n+1) k i hk vs,actualGridProfile_mean (n+1) k i hk ws,
    actualGridProfile_second hk vs hV,actualGridProfile_second hk ws hW]

end
end V8.RealModel.ScreenGrid
