import BatchHard
open MeasureTheory ProbabilityTheory Matrix Real Finset InnerProductSpace Filter Topology
namespace Polar
noncomputable section
variable {n k : ℕ}
local notation "J" => Fin (n+1)
local notation "Mat" => Matrix J J ℝ
local notation "V" => Ambient n
local notation "μG" => stdGaussian (Ambient n)

universe v
lemma pad_blocks {q : Policy V} {b B : ℕ} {u : ℝ} (h : batched q k b u)
    (hB : b ≤ B) : batched q k B u := by
  obtain ⟨t,st,ord,last,blocks,cost⟩ := h
  refine ⟨fun i => t (i-(B-b)),by simpa using st,fun i j ij => ord (Nat.sub_le_sub_right ij _),
    ?_,?_,cost⟩
  · change t (B-(B-b)) = k
    rw [show B-(B-b)=b by omega,last]
  intro j hj
  change blockFixed q (t (j-(B-b))) (t (j+1-(B-b)))
  by_cases a : j < B-b
  · rw [show j+1-(B-b)=0 by omega,st]
    intro _ _ _ i hi
    omega
  rw [show j+1-(B-b) = (j-(B-b))+1 by omega]
  exact blocks _ (by omega)

/-- A guaranteed normalized fraction on an unbounded set of dimensions
for at least one fixed positive tolerance. The policy, seed law and
padded horizon are inside the dimension quantifier. -/
def reaches (B : ℕ) (u r : ℝ) : Prop :=
  ∃ ε : ℝ, 0 < ε ∧ ∃ᶠ m : ℕ in atTop, ∃ (k : ℕ) (Ξ : Type v) (_ : MeasurableSpace Ξ)
    (ν : Measure Ξ) (_ : IsProbabilityMeasure ν) (P : RawPolicy m k Ξ),
    (∀ w, batched (P.query w) k B u) ∧
    ∀ x ∈ scaledClass m ε, rawRegret ν P x ≤ 1 - r*√u/alpha

theorem necessary_batches (B : ℝ → ℕ)
    (achieve : ∀ r : ℝ, 0 < r → r < 1 → ∀ᶠ u : ℝ in 𝓝[>] 0, reaches.{v} (B u) u r) :
    Tendsto B (𝓝[>] 0) atTop := by
  refine tendsto_atTop.2 (fun N => ?_)
  let r := (1+max 0 (fixedCoeff N))/2
  have hr : 0 < r := by unfold r; linarith [le_max_left (0:ℝ) (fixedCoeff N)]
  have hlo : fixedCoeff N < r := by
    unfold r; linarith [le_max_right (0:ℝ) (fixedCoeff N),fixed_strict N]
  have hup : r < 1 := by
    unfold r
    linarith [max_lt (show (0:ℝ)<1 by norm_num) (fixed_strict N)]
  have ha := alpha_pos
  have hl : Tendsto (fun u : ℝ => r*√u/alpha) (𝓝[>] 0) (𝓝 0) := by
    simpa using (((continuous_sqrt.tendsto 0).const_mul r).div_const alpha).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin,achieve r hr hup,hl.eventually (gt_mem_nhds zero_lt_one)]
    with u hu hgu c
  have hpos : 0 < u := hu
  by_contra! hN
  obtain ⟨ε,he,hg⟩ := hgu
  have gap : √u * fixedCoeff N < (r*√u/alpha)*alpha := by
    rw [div_mul_cancel₀ _ ha.ne',mul_comm r]
    exact mul_lt_mul_of_pos_left hlo (sqrt_pos.mpr hpos)
  have bad := batch_hard_input.{v} N hpos he ⟨by positivity,c.le⟩ gap
  obtain ⟨m,⟨k,Ξ,ms,ν,pr,P,b,win⟩,fail⟩ := (hg.and_eventually bad).exists
  obtain ⟨x,hx,hbad⟩ := fail k Ξ ν P (fun w => pad_blocks (b w) hN.le)
  exact not_le_of_gt hbad (win x hx)

end
end Polar

#print axioms Polar.pad_blocks
#print axioms Polar.necessary_batches
