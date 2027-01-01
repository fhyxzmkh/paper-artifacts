import UniformRate
open Filter Topology
noncomputable section
namespace NNM

lemma eventually_quad (a b c : ℝ) (ha : a ≠ 0) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, a*t^2 + b*t + c ≠ 0 := by
  by_cases hc : c = 0
  · subst c
    by_cases hb : b = 0
    · subst b
      filter_upwards [self_mem_nhdsWithin] with t ht
      have p : 0 < t := ht
      simpa using mul_ne_zero ha (pow_ne_zero 2 p.ne')
    have g : Continuous (fun t : ℝ => a*t+b) := by fun_prop
    have e := g.continuousWithinAt (s:=Set.Ioi (0:ℝ)) (x:=0)
    filter_upwards [e.eventually_ne (by simpa using hb),self_mem_nhdsWithin] with t h ht
    have p : 0 < t := ht
    rw [show a*t^2+b*t+0 = (a*t+b)*t by ring]
    exact mul_ne_zero h p.ne'
  have g : Continuous (fun t : ℝ => a*t^2+b*t+c) := by fun_prop
  exact (g.continuousWithinAt (s:=Set.Ioi 0) (x:=0)).eventually_ne (by simpa using hc)

lemma pow_sep (i j : ℕ) (h : i < j) : 2*(2:ℝ)^i ≤ 2^j := by
  rw [mul_comm,←pow_succ]
  exact pow_le_pow_right₀ (by norm_num) h

lemma slope_ne (i j k : ℕ) (ne : j ≠ k) :
    ((2:ℝ)^i-2^j)^2 ≠ (2^i-2^k)^2 := by
  have h : (2:ℝ)^j ≠ 2^k := (pow_right_strictMono₀ (by norm_num : (1:ℝ)<2)).injective.ne ne
  intro e
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp e with eq|eq
  · exact h (by linarith)
  by_cases a : i < j
  · linarith [pow_sep i j a,show 0 < (2:ℝ)^k by positivity]
  by_cases b : i < k
  · linarith [pow_sep i k b,show 0 < (2:ℝ)^j by positivity]
  have u := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_of_not_gt a)
  have v := pow_le_pow_right₀ (by norm_num : (1:ℝ)≤2) (le_of_not_gt b)
  exact h (by linarith)
end NNM
