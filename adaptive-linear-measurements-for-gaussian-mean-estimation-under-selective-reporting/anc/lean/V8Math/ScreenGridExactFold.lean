import V8Math.ScreenGridExactCell

open MeasureTheory Set
set_option autoImplicit false
set_option maxHeartbeats 450000

namespace V8.RealModel.ScreenGrid
noncomputable section

def actualGridAggregate (N k : ℕ) : ℕ → List ℕ → RealMoments
  | _, [] => RealMoments.empty
  | i, v::vs => (actualGridCell N k i v).merge (actualGridAggregate N k (i+1) vs)

def actualGridRawTotal (N k : ℕ) : ℕ → List ℕ → Reports N → ℝ
  | _, [], _ => 0
  | i, v::vs, u => actualGridCellTotal N k i v u+actualGridRawTotal N k (i+1) vs u

theorem actualGridRawTotal_memLp (N k i : ℕ) (vs : List ℕ) :
    MemLp (actualGridRawTotal N k i vs) 2 (uniformSample N) := by
  induction vs generalizing i with
  | nil => exact memLp_const (0:ℝ)
  | cons v vs ih =>
    exact (actualGridCellTotal_memLp N k i v).add (ih (i+1))

theorem actualGridAggregate_mean (N k i : ℕ) (vs : List ℕ) :
    (actualGridAggregate N k i vs).mean =
      (∫ u, actualGridRawTotal N k i vs u ∂uniformSample N)*momentScale := by
  induction vs generalizing i with
  | nil => simp [actualGridAggregate,RealMoments.empty,actualGridRawTotal]
  | cons v vs ih =>
    let X := actualGridCellTotal N k i v
    let Y := actualGridRawTotal N k (i+1) vs
    let P := uniformSample N
    have hiX : Integrable X P := (actualGridCellTotal_memLp N k i v).integrable one_le_two
    have hiY : Integrable Y P := (actualGridRawTotal_memLp N k (i+1) vs).integrable one_le_two
    have he : (∫ u, X u+Y u ∂P) = (∫ u, X u ∂P)+(∫ u, Y u ∂P) := integral_add hiX hiY
    change (actualGridCell N k i v).mean+(actualGridAggregate N k (i+1) vs).mean =
      (∫ u, X u+Y u ∂P)*momentScale
    rw [actualGridCellTotal_mean,ih (i+1),he]
    dsimp only [X,Y,P]
    ring

theorem actualGridAggregate_cross {n k i s : ℕ} (hk : 0 < k) (his : i < s)
    (vs : List ℕ) (hB : cellMassNumerator (s+vs.length) ≤ cellMassDenominator (n+1)) (v : ℕ) :
    (∫ u, actualGridCellTotal (n+1) k i v u*actualGridRawTotal (n+1) k s vs u ∂uniformSample (n+1))*
        (momentScale*gridDenominator) =
      (actualGridCell (n+1) k i v).width * (actualGridAggregate (n+1) k s vs).shifted := by
  induction vs generalizing s with
  | nil => simp [actualGridAggregate,RealMoments.empty,actualGridRawTotal]
  | cons w vs ih =>
    let N := n+1
    let P := uniformSample N
    let X := actualGridCellTotal N k i v
    let H := actualGridCellTotal N k s w
    let T := actualGridRawTotal N k (s+1) vs
    have hB' : cellMassNumerator (s+1+vs.length) ≤ cellMassDenominator N := by
      rw [show s+1+vs.length = s+(w::vs).length by simp only [List.length_cons]; omega]
      exact hB
    have hBs : cellMassNumerator (s+1) ≤ cellMassDenominator N :=
      (cellMassNumerator_mono (Nat.le_add_right _ _)).trans hB'
    have hHead := actualGridCells_cross hk his hBs v w
    have hTail := ih (his.trans s.lt_succ_self) hB'
    have hX : MemLp X 2 P := actualGridCellTotal_memLp N k i v
    have hHT : Integrable (fun u => X u*H u) P :=
      hX.integrable_mul (actualGridCellTotal_memLp N k s w)
    have hTT : Integrable (fun u => X u*T u) P :=
      hX.integrable_mul (actualGridRawTotal_memLp N k (s+1) vs)
    have hI : (∫ u, X u*(H u+T u) ∂P) = (∫ u, X u*H u ∂P)+(∫ u, X u*T u ∂P) := by
      simp_rw [mul_add]
      exact integral_add hHT hTT
    change (∫ u, X u*(H u+T u) ∂P)*(momentScale*gridDenominator) =
      (actualGridCell N k i v).width*((actualGridCell N k s w).shifted+
        (actualGridAggregate N k (s+1) vs).shifted)
    rw [hI,add_mul]
    exact (congrArg₂ (·+·) hHead hTail).trans (by ring)

theorem actualGridAggregate_second {n k i : ℕ} (hk : 0 < k) (vs : List ℕ)
    (hB : cellMassNumerator (i+vs.length) ≤ cellMassDenominator (n+1)) :
    (actualGridAggregate (n+1) k i vs).square =
      (∫ u, (actualGridRawTotal (n+1) k i vs u)^2 ∂uniformSample (n+1))*(momentScale*gridDenominator) := by
  induction vs generalizing i with
  | nil => simp [actualGridAggregate,RealMoments.empty,actualGridRawTotal]
  | cons v vs ih =>
    let N := n+1
    let P := uniformSample N
    let X := actualGridCellTotal N k i v
    let Y := actualGridRawTotal N k (i+1) vs
    let U (u : Reports N) := X u^2+Y u^2
    let V (u : Reports N) := X u*Y u
    have hX : MemLp X 2 P := actualGridCellTotal_memLp N k i v
    have hY : MemLp Y 2 P := actualGridRawTotal_memLp N k (i+1) vs
    have iX : Integrable (fun u => X u^2) P := hX.integrable_sq
    have iY : Integrable (fun u => Y u^2) P := hY.integrable_sq
    have iU : Integrable U P := iX.add iY
    have iV : Integrable V P := hX.integrable_mul hY
    have e (u : Reports N) : (X u+Y u)^2 = U u+2*V u := by unfold U V; ring
    have hI₁ : (∫ u, U u+2*V u ∂P) = (∫ u, U u ∂P)+(∫ u, 2*V u ∂P) :=
      integral_add iU (iV.const_mul _)
    have hI₂ : (∫ u, U u ∂P) = (∫ u, X u^2 ∂P)+(∫ u, Y u^2 ∂P) := integral_add iX iY
    have hI : (∫ u, (X u+Y u)^2 ∂P) =
        (∫ u, X u^2 ∂P)+(∫ u, Y u^2 ∂P)+2*(∫ u, V u ∂P) := by
      simp_rw [e]
      rw [hI₁,hI₂,integral_const_mul]
    have hB' : cellMassNumerator (i+1+vs.length) ≤ cellMassDenominator N := by
      rw [show i+1+vs.length = i+(v::vs).length by simp only [List.length_cons]; omega]
      exact hB
    have hCell := actualGridCellTotal_second N k i v
    have hTail := ih (i := i+1) hB'
    have hCross := actualGridAggregate_cross hk i.lt_succ_self vs hB' v
    change (actualGridCell N k i v).square+(actualGridAggregate N k (i+1) vs).square+
      2*(actualGridCell N k i v).width*(actualGridAggregate N k (i+1) vs).shifted =
        (∫ u, (X u+Y u)^2 ∂P)*(momentScale*gridDenominator)
    rw [hCell,hTail,mul_assoc 2,← hCross,hI]
    dsimp only [X,Y,V,P,N]
    ring

end
end V8.RealModel.ScreenGrid
