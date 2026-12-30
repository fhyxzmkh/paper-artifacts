import Single
import Paper.SharpOrder
set_option autoImplicit false
set_option maxHeartbeats 650000
noncomputable section
open Paper Filter Topology
namespace Sprint

def dim (m : ℕ) : ℕ := 4^(m+1)
def users (m : ℕ) := dim m / 100 + 1
theorem dim_pos (m : ℕ) : 0 < dim m := by unfold dim; positivity
theorem users_pos (m : ℕ) : 0 < users m := Nat.succ_pos _

theorem dim_top : Tendsto dim atTop atTop := by
  exact (tendsto_pow_atTop_atTop_of_one_lt (by decide : 1 < (4:ℕ))).comp
    (tendsto_add_atTop_nat 1)

theorem users_top : Tendsto users atTop atTop := by
  apply tendsto_atTop.2
  intro b
  filter_upwards [dim_top.eventually (eventually_ge_atTop (100*b))] with m hm
  unfold users
  omega

theorem ratio : Tendsto (aspectRatio users dim) atTop (𝓝 100) := by
  have g : Tendsto (fun m => (users m : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp users_top
  have e : Tendsto (fun m => (100:ℝ)-100/(users m:ℝ)) atTop (𝓝 100) := by
    simpa using (tendsto_const_nhds (x:=(100:ℝ))).sub ((tendsto_const_nhds (x:=(100:ℝ))).div_atTop g)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le e tendsto_const_nhds
  · intro m
    have h : 0 < (users m : ℝ) := by exact_mod_cast users_pos m
    unfold aspectRatio
    field_simp
    have l : 100 * users m ≤ dim m + 100 := by unfold users;omega
    have le : 100 * (users m:ℝ) ≤ (dim m:ℝ) + 100 := by exact_mod_cast l
    linarith
  · intro m
    have h : 0 < (users m : ℝ) := by exact_mod_cast users_pos m
    unfold aspectRatio
    rw [div_le_iff₀ h]
    change (dim m:ℝ) ≤ 100 * (users m:ℝ)
    exact_mod_cast (show dim m ≤ 100 * users m by unfold users;omega)

def witness (p : Budget) (m : ℕ) : Channel (dim m) :=
  channel (frame m) p (dim_pos m)

theorem eventually_upper (p : Budget) :
    ∀ᶠ m in atTop, jointRisk (users m) (witness p m) ≤ (1-79/10000*p.a^2)/4 := by
  have h : Tendsto (fun m => (users m:ℝ)/dim m) atTop (𝓝 (1/100)) := by
    simpa only [aspectRatio,inv_div,one_div,Function.comp_def] using
      ratio.inv₀ (by norm_num : (100:ℝ) ≠ 0)
  have g : Tendsto (fun m => (dim m:ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp dim_top
  filter_upwards [g.eventually (eventually_ge_atTop ((10:ℝ)^12)),
    h.eventually (Ici_mem_nhds (by norm_num : (999:ℝ)/100000 < 1/100)),
    h.eventually (Iic_mem_nhds (by norm_num : (1:ℝ)/100 < 1001/100000))] with m hm fl fh
  rw [le_div_iff₀ (by norm_num : (0:ℝ)<4),mul_comm]
  exact finite_risk (frame m) p (dim_pos m) hm (users_pos m) fl fh

#print axioms eventually_upper
end Sprint
