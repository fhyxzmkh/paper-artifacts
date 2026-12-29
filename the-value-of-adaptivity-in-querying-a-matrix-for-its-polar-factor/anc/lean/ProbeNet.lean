import Empirical
open Real Filter Topology Metric
namespace Polar
noncomputable section

structure Probe where
  f : ℝ → ℝ
  base : f 0 = 0
  lip : ∀ x y, |f x - f y| ≤ |x-y|

lemma probe_cont (u : Probe) : Continuous u.f := by
  apply LipschitzWith.continuous (K:=1)
  apply LipschitzWith.of_dist_le_mul
  intro x y
  simpa [Real.dist_eq] using u.lip x y

lemma probe_bounded (u : Probe) (x : ℝ) (hx : x ∈ Set.Icc (0:ℝ) 2) :
    u.f x ∈ Set.Icc (-2:ℝ) 2 := by
  have hu := u.lip x 0
  rw [u.base,sub_zero,sub_zero,abs_of_nonneg hx.1] at hu
  exact abs_le.mp (hu.trans hx.2)

theorem finite_net {ε : ℝ} (he : 0 < ε) :
    ∃ T : Set Probe, T.Finite ∧ ∀ f : Probe, ∃ g ∈ T,
      ∀ x ∈ Set.Icc (0:ℝ) 2, |f.f x-g.f x| ≤ ε := by
  let e := ε/4
  have hp : 0 < e := by unfold e; positivity
  obtain ⟨s,hs,fs,cov⟩ := finite_cover_balls_of_compact
    (isCompact_Icc (a:=(0:ℝ)) (b:=2)) hp
  let := fs.fintype
  let r := fun f : Probe => fun i : s => f.f i
  have tot : TotallyBounded (Set.range r) := by
    have hc : IsCompact (Set.Icc (fun _ : s => (-2:ℝ)) (fun _ => 2)) := isCompact_Icc
    apply hc.totallyBounded.subset
    rintro _ ⟨f,rfl⟩
    exact ⟨fun i => (probe_bounded f _ (hs i.property)).1,
      fun i => (probe_bounded f _ (hs i.property)).2⟩
  obtain ⟨t,ht,ft,ct⟩ := Metric.finite_approx_of_totallyBounded tot e hp
  choose g hg using (fun i : t => ht i.property)
  have := ft.to_subtype
  refine ⟨Set.range g, Set.finite_range _, fun f => ?_⟩
  obtain ⟨z,hz,close⟩ := Set.mem_iUnion₂.mp (ct (Set.mem_range_self f))
  let j : t := ⟨z,hz⟩
  refine ⟨g j,Set.mem_range_self _,?_⟩
  intro x hx
  obtain ⟨y,hy,hxy⟩ := Set.mem_iUnion₂.mp (cov hx)
  have hd : dist (r f) (r (g j)) < e := by rw [hg]; exact close
  have hk : dist (f.f y) ((g j).f y) < e :=
    (dist_le_pi_dist (r f) (r (g j)) ⟨y,hy⟩).trans_lt hd
  rw [Real.dist_eq] at hk
  rw [Metric.mem_ball,Real.dist_eq] at hxy
  have a := (f.lip x y).trans hxy.le
  have b := ((g j).lip x y).trans hxy.le
  have eq : ε = 4*e := by unfold e;ring
  rw [abs_le] at a b ⊢
  rw [abs_lt] at hk
  constructor <;> linarith

end
end Polar

#print axioms Polar.probe_cont
#print axioms Polar.probe_bounded
#print axioms Polar.finite_net
