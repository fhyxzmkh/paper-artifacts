import V8Math.ScreenGridRoundedCell
import V8Math.ScreenGridEnvelope

open Set
set_option autoImplicit false
set_option maxHeartbeats 1050000
namespace V8.RealModel
noncomputable section
namespace ScreenGrid

theorem MomentAccumulator.empty_merge (x : MomentAccumulator) : empty.merge x=x := by
  cases x
  simp [empty,merge]

theorem MomentAccumulator.merge_empty (x : MomentAccumulator) : x.merge empty=x := by
  cases x
  simp [empty,merge]

def lowAggregate : List RoundedGridCell → MomentAccumulator
  | [] => .empty
  | c::cs => (c.atValue c.lower).merge (lowAggregate cs)

def cutSuffixes : List RoundedGridCell → MomentAccumulator × List (RoundedGridCell × MomentAccumulator)
  | [] => (.empty,[])
  | c::cs =>
    let z := cutSuffixes cs
    ((c.atValue c.lower).merge z.1,(c,z.1)::z.2)

theorem cutSuffixes_low : ∀ cells : List RoundedGridCell, (cutSuffixes cells).1=lowAggregate cells := by
  intro cells
  induction cells with
  | nil => rfl
  | cons c cs ih => simp only [cutSuffixes,lowAggregate,ih]

def cutPrefixScan (front : MomentAccumulator) : List (RoundedGridCell × MomentAccumulator) →
    List MomentAccumulator
  | [] => [front]
  | (c,s)::cs =>
    front.merge ((c.atValue c.lower).merge s)::
      cutPrefixScan (front.merge (c.atValue c.upper)) cs

def explicitCuts (front : MomentAccumulator) : List RoundedGridCell → List MomentAccumulator
  | [] => [front]
  | c::cs => front.merge (lowAggregate (c::cs))::
    explicitCuts (front.merge (c.atValue c.upper)) cs

theorem cutPrefixScan_eq (front : MomentAccumulator) (cells : List RoundedGridCell) :
    cutPrefixScan front (cutSuffixes cells).2 = explicitCuts front cells := by
  induction cells generalizing front with
  | nil => rfl
  | cons c cs ih =>
    simp only [cutSuffixes,cutPrefixScan,explicitCuts,lowAggregate,cutSuffixes_low,ih]

def roundedCutMoments (cells : List RoundedGridCell) : List MomentAccumulator :=
  cutPrefixScan .empty (cutSuffixes cells).2

def roundedMeanDenominator (k : ℕ) : ℕ := k*10^6*momentScale

def roundedEnvelopeDenominator (n k : ℕ) : ℕ :=
  (n+1-k)*gridDenominator*(roundedMeanDenominator k)^2

def centeredVarianceNumerator (n : ℕ) (s : MomentAccumulator) : ℤ :=
  (n+1:ℕ)*((momentScale:ℤ)*s.square-gridDenominator*s.mean^2)

def raisedVarianceNumerator (n k : ℕ) (s : MomentAccumulator) (origin : ℤ) : ℤ :=
  centeredVarianceNumerator n s+(n+1-k:ℕ)*(gridDenominator:ℤ)*(s.mean-origin)^2

def modifiedRaisedNumerator (n k : ℕ) (s : MomentAccumulator) (origin : ℤ) : ℤ :=
  5*raisedVarianceNumerator n k s origin -
    2*(s.mean-origin)*(n+1-k:ℕ)*(gridDenominator:ℤ)*roundedMeanDenominator k

theorem rounded_variance_exact {n k : ℕ} (hk : 0 < k) (hkn : k ≤ n) (m : MomentAccumulator) :
    let mean := (m.mean:ℝ)/roundedMeanDenominator k
    let second := (m.square:ℝ)/((gridDenominator:ℝ)*(k*10^6)^2*momentScale)
    let ρ := (k:ℝ)/(n+1-k)
    (1+ρ)*(second-mean^2) = (centeredVarianceNumerator n m:ℝ)/roundedEnvelopeDenominator n k := by
  have hN : (k:ℝ) ≤ n := by exact_mod_cast hkn
  have hK : 0 < (k:ℝ) := by exact_mod_cast hk
  have hG : 0 < (gridDenominator:ℝ) := by exact_mod_cast (show 0 < gridDenominator by decide)
  have hS : 0 < (momentScale:ℝ) := by norm_num [momentScale]
  have hH : 0 < (n:ℝ)+1-k := by linarith only [hN]
  dsimp only [roundedMeanDenominator,roundedEnvelopeDenominator,centeredVarianceNumerator]
  push_cast [Nat.cast_sub (hkn.trans n.le_succ)]
  field_simp [hH.ne',hG.ne',hS.ne',hK.ne']
  ring

end ScreenGrid
end
end V8.RealModel