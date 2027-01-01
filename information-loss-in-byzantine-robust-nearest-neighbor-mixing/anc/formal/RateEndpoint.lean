import RateLaw
open Filter Topology
noncomputable section
namespace NNM

theorem panel_constants (P h f m t : ℝ) (hp : 0 < P) (ph : 1 < h) (pf : 0 < f)
    (pm : 0 < m) (pt : 0 < t) (lt : t < Real.sqrt (3/4)) :
    let b := t / Real.sqrt P
    let a := f*b/h
    0 ≤ a ∧ P*b^2 < 3/4 ∧ h*a = f*b ∧
    P*a = t*Real.sqrt P*(h-1)/(2*m)*(2*m*f/(h*(h-1))) ∧
    (P*a)^2 = t^2*P*f/m*(m*f/h^2) := by
  have hh : 0 < h := by linarith
  intro b a
  have bal : h*a = f*b := by unfold a; field_simp
  have eq : h*(P*a) = f*t*Real.sqrt P := by
    rw [mul_left_comm,bal]
    unfold b
    field_simp
    rw [Real.sq_sqrt hp.le]
  refine ⟨by unfold a b; positivity,?_,bal,?_⟩
  · unfold b
    rw [div_pow,Real.sq_sqrt hp.le,mul_div_cancel₀ _ hp.ne']
    nlinarith [Real.sq_sqrt (show (0:ℝ) ≤ 3/4 by norm_num)]
  have r := ratios h f m t (Real.sqrt P) _ _ _ ph pf pm rfl rfl eq
  rwa [Real.sq_sqrt hp.le] at r

-- Uniform risk coefficients must dominate the two limiting constants.
theorem panel_endpoint (P h f m C K : ℝ)
    (all : ∀ t : ℝ, 0 < t → t < Real.sqrt (3/4) →
      t*Real.sqrt P*(h-1)/(2*m) ≤ C ∧ t^2*P*f/m ≤ K) :
    Real.sqrt (3/4)*Real.sqrt P*(h-1)/(2*m) ≤ C ∧ (3/4)*P*f/m ≤ K := by
  let θ := Real.sqrt (3/4)
  let F := fun t : ℝ => t*Real.sqrt P*(h-1)/(2*m)
  let G := fun t : ℝ => t^2*P*f/m
  have e : ∀ᶠ t in 𝓝[<] θ, F t ≤ C ∧ G t ≤ K := by
    have p : 0 < θ := by unfold θ; positivity
    filter_upwards [mem_nhdsWithin_of_mem_nhds (Ioi_mem_nhds p),self_mem_nhdsWithin] with t h1 h2
    exact all t h1 h2
  have u : F θ ≤ C := le_of_tendsto ((show Continuous F by unfold F; fun_prop).continuousWithinAt)
    (e.mono fun _ he => he.1)
  have v : G θ ≤ K := le_of_tendsto ((show Continuous G by unfold G; fun_prop).continuousWithinAt)
    (e.mono fun _ he => he.2)
  unfold G θ at v
  rw [Real.sq_sqrt (by norm_num)] at v
  exact ⟨u,v⟩
end NNM
