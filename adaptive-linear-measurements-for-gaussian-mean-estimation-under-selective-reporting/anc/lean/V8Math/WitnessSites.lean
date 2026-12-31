import V8Math.GaussianGrid

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace V8.RealModel
noncomputable section

theorem phi_anti_nonneg {x y : ℝ} (hx : 0 ≤ x) (h : x ≤ y) : phi y ≤ phi x := by
  rw [phi_eq,phi_eq]
  gcongr

theorem gaussian_box_between {x a b p q : ℝ} (ha : GaussianBox a p q)
    (hb : GaussianBox b p q) (hp : 0 ≤ a) (hl : a ≤ x) (hu : x ≤ b) :
    GaussianBox x p q :=
  ⟨hb.1.trans_le (phi_anti_nonneg (hp.trans hl) hu),(phi_anti_nonneg hp hl).trans_lt ha.2.1,
    hb.2.2.1.trans_le (Q_anti.antitone hu),(Q_anti.antitone hl).trans_lt ha.2.2.2⟩

def witnessSD := √(0.93:ℝ)

theorem witnessSD_sq : witnessSD^2 = 0.93 := Real.sq_sqrt (by norm_num)

theorem witnessSD_bounds : 0.96436507609929 < witnessSD ∧ witnessSD < 0.96436507609930 := by
  have h : 0 < witnessSD := Real.sqrt_pos_of_pos (by norm_num)
  constructor
  · apply lt_of_pow_lt_pow_left₀ 2 h.le
    rw [witnessSD_sq]
    norm_num
  · apply lt_of_pow_lt_pow_left₀ 2 (by norm_num)
    rw [witnessSD_sq]
    norm_num

theorem gaussian_siteA :
    GaussianBox (1.2/witnessSD) 0.1839424979 0.1066868535 := by
  obtain ⟨h₁,h₂⟩ := witnessSD_bounds
  have hp : 0 < witnessSD := by linarith
  apply gaussian_box_between gaussian_siteAL gaussian_siteAH (by norm_num)
  · rw [le_div_iff₀ hp];linarith
  · rw [div_le_iff₀ hp];linarith

theorem gaussian_siteB :
    GaussianBox (2/witnessSD) 0.0464454781 0.0190441421 := by
  obtain ⟨h₁,h₂⟩ := witnessSD_bounds
  have hp : 0 < witnessSD := by linarith
  apply gaussian_box_between gaussian_siteBL gaussian_siteBH (by norm_num)
  · rw [le_div_iff₀ hp];linarith
  · rw [div_le_iff₀ hp];linarith

theorem count_site_table :
    2.55 < H 2.25 ∧ 560 < 1000000*Q 3.25 ∧
    200 < 1000000*Q 3.50 ∧ 1000000*Q 3.50 < 240 ∧ 10 < 1000000*Q 4.25 := by
  obtain ⟨h₁,_,_,h₂⟩ := gaussian_site225
  have h₃ := gaussian_site325.2.2.1
  obtain ⟨h₄,h₅⟩ := gaussian_site350.2.2
  have h₆ := gaussian_site425.2.2.1
  unfold H
  rw [lt_div_iff₀ (Q_pos _)]
  constructor
  · linarith
  exact ⟨by linarith,by linarith,by linarith,by linarith⟩

end
end V8.RealModel
