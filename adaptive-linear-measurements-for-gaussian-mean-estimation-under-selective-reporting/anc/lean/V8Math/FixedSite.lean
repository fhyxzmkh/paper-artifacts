import V8Math.FixedBridge
import V8Math.WitnessSites

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

open TailBridge

def tailIndex (t : ℝ) := t^3/phi t

theorem tailIndex_cont : Continuous tailIndex :=
  (continuous_id.pow 3).div phi_cont fun x => (phi_pos x).ne'

theorem tailIndex_mono : StrictMonoOn tailIndex (Ici 0) := by
  intro x hx y hy hxy
  exact div_lt_div₀ (pow_lt_pow_left₀ hxy (mem_Ici.mp hx) (by decide : 3 ≠ 0))
    (phi_anti_nonneg (mem_Ici.mp hx) hxy.le) (pow_nonneg (mem_Ici.mp hy) _)
    (phi_pos _)

theorem tailIndex_exists {z : ℝ} (hz : 0 < z) : ∃! t : ℝ, 0 < t ∧ tailIndex t = z := by
  have hp : 0 < z+1 := by linarith
  have hφ : phi (z+1) ≤ 1 := by
    apply (phi_anti_nonneg (le_refl 0) hp.le).trans
    rw [phi_eq]
    simp only [zero_pow (by decide : 2 ≠ 0),neg_zero,zero_div,exp_zero,mul_one]
    exact show stdPeak ≤ 1 by linarith [peak_interval.2]
  have hu : z ≤ tailIndex (z+1) := by
    apply le_trans _ (le_div_self (pow_nonneg hp.le 3) (phi_pos _) hφ)
    exact (le_add_of_nonneg_right zero_le_one).trans
      (le_self_pow₀ (by linarith : 1 ≤ z+1) (by decide))
  obtain ⟨x,hx,he⟩ := intermediate_value_Icc hp.le tailIndex_cont.continuousOn
    (show z ∈ Icc (tailIndex 0) (tailIndex (z+1)) from ⟨by simpa [tailIndex] using hz.le,hu⟩)
  have ht : 0 < x := hx.1.lt_of_ne (by
    intro h
    rw [← h] at he
    simp [tailIndex] at he
    linarith)
  exact ⟨x,⟨ht,he⟩,fun y hy => tailIndex_mono.injOn (mem_Ici.mpr hy.1.le)
    (mem_Ici.mpr ht.le) (hy.2.trans he.symm)⟩

variable {m : ℕ} {ε t : ℝ}

theorem fixedSite_iff : FixedSite m ε t ↔
    0 < t ∧ tailIndex t = 2*m*base ε*(radius ε)^2 := by
  rw [FixedSite,tailIndex,div_eq_iff (phi_pos t).ne',eq_comm]

theorem fixedSite_exists (he : ε ∈ Ioc (0:ℝ) (1/2)) (hm : 0 < m) :
    ∃! t : ℝ, FixedSite m ε t := by
  have := base_positive he
  have := (radius_bounds he.1 he.2).1
  simp_rw [fixedSite_iff]
  exact tailIndex_exists (by positivity)

def fixedThreshold (m : ℕ) (ε : ℝ) := Classical.epsilon (FixedSite m ε)

theorem fixedThreshold_spec (he : ε ∈ Ioc (0:ℝ) (1/2)) (hm : 0 < m) :
    FixedSite m ε (fixedThreshold m ε) :=
  Classical.epsilon_spec (fixedSite_exists he hm).exists

end
end V8.RealModel
