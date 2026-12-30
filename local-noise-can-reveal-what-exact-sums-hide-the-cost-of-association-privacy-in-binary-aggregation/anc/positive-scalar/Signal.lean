import Limits
import LinearRow
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
open Paper Filter Topology
namespace Comparison
variable {T n : ℕ → ℕ} {B : ℝ}
variable (g : ∀ j, LinearRow (T j))

def energyN (n : ℕ → ℕ) (j : ℕ) := (n j:ℝ)*(g j).energy + 1/((n j:ℝ)+1)
def signal (n : ℕ → ℕ) (j : ℕ) := Real.sqrt (energyN g n j) / Real.sqrt (n j)

lemma finite_signal (j : ℕ) (hj : 0 < n j) :
    0 < signal g n j ∧ (g j).energy ≤ signal g n j ^ 2 := by
  have h : 0 < (n j:ℝ) := by exact_mod_cast hj
  have he : 0 ≤ (g j).energy := add_nonneg ((g j).moment_nonneg 2)
    (mul_nonneg (by norm_num) ((g j).moment_nonneg 3))
  have h0 : 0 < energyN g n j := by unfold energyN;positivity
  unfold signal
  refine ⟨by positivity,?_⟩
  rw [div_pow,Real.sq_sqrt h0.le,Real.sq_sqrt h.le,le_div_iff₀ h,mul_comm]
  exact le_add_of_nonneg_right (by positivity)

lemma signal_limits (hn : Tendsto n atTop atTop)
    (h2 : Tendsto (fun j => (n j:ℝ)*(g j).moment 2) atTop (𝓝 (B^2)))
    (h4 : Tendsto (fun j => (n j:ℝ)*(g j).moment 4) atTop (𝓝 0)) (hb : 0 ≤ B) :
    Tendsto (signal g n) atTop (𝓝 0) ∧
    Tendsto (fun j => Real.sqrt (n j) * signal g n j) atTop (𝓝 B) := by
  have h3 : Tendsto (fun j => (n j:ℝ)*(g j).moment 3) atTop (𝓝 0) := by
    have h := (h2.mul h4).sqrt
    rw [mul_zero,Real.sqrt_zero] at h
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h
    · intro j
      exact mul_nonneg (Nat.cast_nonneg _) ((g j).moment_nonneg _)
    intro j
    apply Real.le_sqrt_of_sq_le
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (g j).third (sq_nonneg (n j:ℝ))).trans_eq (by ring)
  have hn' : Tendsto (fun j => (n j:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hn
  have inv : Tendsto (fun j => 1/((n j:ℝ)+1)) atTop (𝓝 0) :=
    (tendsto_atTop.2 fun a => (hn'.eventually (eventually_ge_atTop a)).mono
      fun j hj => show a ≤ (n j:ℝ)+1 by linarith).const_div_atTop _
  have he : Tendsto (energyN g n) atTop (𝓝 (B^2)) := by
    have e := (h2.add (h3.const_mul 2)).add inv
    rw [mul_zero,add_zero,add_zero] at e
    refine e.congr (fun j => ?_)

    unfold energyN LinearRow.energy
    ring
  have hh := he.sqrt
  rw [Real.sqrt_sq hb] at hh
  refine ⟨hh.div_atTop (Real.tendsto_sqrt_atTop.comp hn'),hh.congr' ?_⟩
  filter_upwards [hn.eventually (eventually_gt_atTop 0)] with j hj
  have h : 0 < (n j:ℝ) := by exact_mod_cast hj
  unfold signal
  field_simp

#print axioms signal_limits
end Comparison
