import V8Math.OrderFixedInverse
import V8Math.TargetPrefix
import V8Math.TargetNecessary
import Mathlib.Order.Filter.Prod

open Real MeasureTheory ProbabilityTheory Set Filter
open scoped Real Topology
set_option autoImplicit false
set_option maxHeartbeats 220000

namespace V8.RealModel
noncomputable section

variable {ι : Type*} {F : Filter ι} {ε u : ι → ℝ}

/-- The individual-access and single-batch conclusions at arbitrary parameter sequences. -/
theorem fixed_target_budgets {ξ : ℝ} (hξ : 0 < ξ)
    (he : ∀ᶠ i in F, ε i ∈ Ioc (0:ℝ) (1/2)) (hu : Tendsto u F atTop) :
    ∀ᶠ i in F,
      let δ := radius (ε i)/u i
      let S := starBudget (ε i) (u i)
      ∃ M : ℕ, targetReportBudget (ε i) δ = (M : WithTop ℕ) ∧
        (1-ξ)*S ≤ M ∧ (M:ℝ) ≤ (1+ξ)*S ∧
        ∀ N ≥ M, ∃ m : ℕ, targetQueryBudget N 1 (ε i) δ = (m : WithTop ℕ) ∧
          (1-ξ)*S ≤ m ∧ m ≤ M := by
  let b := 1+ξ/2
  let n := fun i => ⌈b*starBudget (ε i) (u i)⌉₊
  have hb1 : 1 < b := by dsimp [b]; linarith
  have hb : 0 < b := zero_lt_one.trans hb1
  have hS := star_growth he hu
  have hn : ∀ᶠ i in F, |(n i:ℝ)-b*starBudget (ε i) (u i)| ≤ 1 := by
    filter_upwards [hS.eventually (eventually_gt_atTop 0)] with i hi
    exact abs_le.mpr ⟨by dsimp [n]; linarith [Nat.le_ceil (b*starBudget (ε i) (u i))],
      by dsimp [n]; linarith [Nat.ceil_lt_add_one (mul_pos hb hi).le]⟩
  have hlim := star_rounded_fixed_risk_limit he hu hb hn (N:=n) (Eventually.of_forall fun _ => le_rfl)
  have hneg : -2*log b < 0 := by linarith [log_pos hb1]
  obtain ⟨U,hU⟩ := fixed_necessary_uniform hξ
  filter_upwards [he,hu.eventually (eventually_ge_atTop U),hu.eventually (eventually_gt_atTop 0),
    hlim.eventually (gt_mem_nhds hneg),hS.eventually (eventually_ge_atTop (2/ξ)),
    hS.eventually (eventually_gt_atTop 0)] with i hei hui hui0 hi hbig hSi
  intro δ S
  have hA := (radius_bounds hei.1 hei.2).1
  have hpos : 0 < (u i)^4/(radius (ε i))^2 := by positivity
  have hFeasible : fixedMinimax (n i) (n i) (ε i) ≤ δ^2 := by
    change (u i)^4/(radius (ε i))^2*(fixedMinimax (n i) (n i) (ε i)-δ^2) < 0 at hi
    by_contra! hbad
    linarith only [hi,mul_nonneg hpos.le (sub_nonneg.mpr hbad.le)]
  have hInd := (fixed_individual (n i) (ε i)).symm.trans_le hFeasible
  have hBudget : targetReportBudget (ε i) δ ≤ (n i : WithTop ℕ) :=
    leastBudget_le_iff.mpr ⟨n i,le_rfl,hInd⟩
  obtain ⟨M,hM,hRep,hRM⟩ := leastBudget_exists_of_le hBudget
  have hlow : (1-ξ)*S ≤ M :=
    hU (u i) hui (ε i) hei M M ((fixed_individual M (ε i)).trans_le hRM)
  have hceil := (Nat.ceil_lt_add_one (mul_pos hb hSi).le).le
  have hcast : (M:ℝ) ≤ (n i:ℝ) := by exact_mod_cast hM
  have hbig' := (div_le_iff₀ hξ).mp hbig
  have hN : (M:ℝ) ≤ (1+ξ)*S := by
    change (n i:ℝ) ≤ b*S+1 at hceil
    change 2 ≤ S*ξ at hbig'
    nlinarith only [hcast,hceil,hbig',show b=1+ξ/2 from rfl]
  refine ⟨M,hRep,hlow,hN,?_⟩
  intro N hN'
  have hQ := targetQueryBudget_le_of_reports hN' (by norm_num : 0 < (1:ℕ)) hRep
  obtain ⟨m,hm,hEq,hQm⟩ := leastBudget_exists_of_le hQ
  have hR := (targetQueryBudget_spec hEq).2
  rw [batch_fixed] at hR
  exact ⟨m,hEq,hU (u i) hui (ε i) hei N m hR,hm⟩

theorem fixed_target_uniform {ξ : ℝ} (hξ : 0 < ξ) :
    ∃ U : ℝ, ∀ u ≥ U, ∀ ε ∈ Ioc (0:ℝ) (1/2),
      let δ := radius ε/u
      let S := starBudget ε u
      ∃ M : ℕ, targetReportBudget ε δ = (M : WithTop ℕ) ∧
        (1-ξ)*S ≤ M ∧ (M:ℝ) ≤ (1+ξ)*S ∧
        ∀ N ≥ M, ∃ m : ℕ, targetQueryBudget N 1 ε δ = (m : WithTop ℕ) ∧
          (1-ξ)*S ≤ m ∧ m ≤ M := by
  let D := Ioc (0:ℝ) (1/2)
  let FF := (atTop : Filter ℝ) ×ˢ 𝓟 D
  have he : ∀ᶠ z : ℝ × ℝ in FF, z.2 ∈ D := Filter.tendsto_snd.eventually (by simp)
  have hu : Tendsto Prod.fst FF atTop := Filter.tendsto_fst
  have hh := fixed_target_budgets hξ he hu
  obtain ⟨p,hp,q,hq,hprod⟩ := eventually_prod_iff.mp hh
  obtain ⟨U,hU⟩ := eventually_atTop.mp hp
  rw [eventually_principal] at hq
  refine ⟨U,?_⟩
  intro u hu' ε he'
  exact hprod (hU u hu') (hq ε he')

end
end V8.RealModel

