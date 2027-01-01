import Mathlib.Order.Filter.AtTopBot.Archimedean
import GraphGap
import Mathlib.Analysis.Real.Sqrt
open Filter Topology
noncomputable section
namespace NNM

def signal (t a : ℝ) (k : ℕ) := 2*t*a*Real.sqrt k
def graphRisk (b t a : ℝ) (k : ℕ) := signal t a k / (b + signal t a k)

theorem tile_signal (k : ℕ) (hk : 0 < k) (t a : ℝ) :
    tileScale k t * a * (Fintype.card (Tail k) : ℝ) = signal t a k := by
  have h : 0 < (k:ℝ) := by exact_mod_cast hk
  have e := Real.sq_sqrt h.le
  simp only [Tail,Fintype.card_prod,Fintype.card_fin,Nat.cast_mul,Nat.cast_ofNat,tileScale,signal]
  field_simp
  nlinarith [congrArg (fun r : ℝ => a*t*r) e]

theorem risk_limit (b t a : ℝ) (hb : 0 ≤ b) (ht : 0 < t) (ha : 0 < a) :
    Tendsto (graphRisk b t a) atTop (𝓝 1) := by
  have h : Tendsto (signal t a) atTop atTop :=
    (Real.tendsto_sqrt_atTop.comp tendsto_natCast_atTop_atTop).const_mul_atTop (by positivity)
  have g : Tendsto (fun k => b + signal t a k) atTop atTop :=
    tendsto_atTop_mono (fun k => le_add_of_nonneg_left hb) h
  have z : Tendsto (fun k => b / (b + signal t a k)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop g
  have e := (tendsto_const_nhds (x := (1:ℝ))).sub z
  rw [sub_zero] at e
  apply e.congr'
  filter_upwards [eventually_gt_atTop (0:ℕ)] with k hk
  change 1-b/(b+signal t a k) = signal t a k/(b+signal t a k)
  have p : 0 < b + signal t a k := by unfold signal; positivity
  field_simp
  ring
end NNM
