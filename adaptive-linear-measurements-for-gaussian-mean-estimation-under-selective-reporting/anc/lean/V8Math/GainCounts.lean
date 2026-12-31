import V8Math.GainUpper
import V8Math.GainFixedLimit

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open scoped Topology

def gainK (m : ℕ) := (m-1)/2
def gainJ (m : ℕ) := (m-1)%2
def gainN (N m : ℕ) := N-(3*gainK m+gainJ m)
def gainQ (m : ℕ) (ε : ℝ) := (gainK m:ℝ)*ε^2
def gainRatio (m : ℕ) := (gainJ m:ℝ)/gainK m

theorem gain_counts {m : ℕ} (hm : 3 ≤ m) :
    0 < gainK m ∧ gainJ m ≤ 1 ∧ gainJ m ≤ gainK m ∧
    m = 1+2*gainK m+gainJ m ∧ 3*gainK m+gainJ m ≤ 2*m := by
  unfold gainK gainJ;omega

theorem gain_count_cast {m : ℕ} (hm : 3 ≤ m) :
    (m:ℝ) = 1+2*(gainK m:ℝ)+gainJ m := by exact_mod_cast (gain_counts hm).2.2.2.1

theorem gainQ_squeeze {m : ℕ} (hm : 3 ≤ m) (ε : ℝ) :
    (m:ℝ)*ε^2/2-ε^2 ≤ gainQ m ε ∧ gainQ m ε ≤ (m:ℝ)*ε^2/2 := by
  have hj : (gainJ m:ℝ) ≤ 1 := by exact_mod_cast (gain_counts hm).2.1
  unfold gainQ
  rw [gain_count_cast hm]
  constructor <;> linarith only [mul_le_mul_of_nonneg_right hj (sq_nonneg ε),
    mul_nonneg (Nat.cast_nonneg (α := ℝ) (gainJ m)) (sq_nonneg ε),sq_nonneg ε]

variable {ι : Type*} {F : Filter ι} {N m : ι → ℕ} {ε : ι → ℝ} {lam : ℝ}

theorem gainQ_limit (hs : ∀ᶠ i in F, 3 ≤ m i)
    (he : Tendsto ε F (𝓝 0)) (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam)) :
    Tendsto (fun i => gainQ (m i) (ε i)) F (𝓝 (lam/2)) := by
  have hu := hm.div_const 2
  have hl := hu.sub (he.pow 2)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),sub_zero] at hl
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
    (hs.mono fun i hi => (gainQ_squeeze hi (ε i)).1)
    (hs.mono fun i hi => (gainQ_squeeze hi (ε i)).2)

theorem gainRatio_limit (hs : ∀ᶠ i in F, 3 ≤ m i) (hp : ∀ᶠ i in F, 0 < ε i)
    (he : Tendsto ε F (𝓝 0)) (hm : Tendsto (fun i => m i*ε i^2) F (𝓝 lam))
    (hl : 0 < lam) : Tendsto (fun i => gainRatio (m i)) F (𝓝 0) := by
  have ht := (he.pow 2).div (gainQ_limit hs he hm) (by positivity)
  rw [zero_pow (by norm_num : (2:ℕ) ≠ 0),zero_div] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
    (Eventually.of_forall fun _ => by unfold gainRatio;positivity) ?_
  filter_upwards [hs,hp] with i hi hei
  have hj : (gainJ (m i):ℝ) ≤ 1 := by exact_mod_cast (gain_counts hi).2.1
  have hk : 0 < (gainK (m i):ℝ) := by exact_mod_cast (gain_counts hi).1
  change gainRatio (m i) ≤ (ε i)^2/gainQ (m i) (ε i)
  unfold gainRatio gainQ
  field_simp
  exact hj

end
end V8.RealModel
