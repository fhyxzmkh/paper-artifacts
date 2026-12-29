import MinimaxBound
open Real MeasureTheory Filter Topology Finset InnerProductSpace
namespace Polar
noncomputable section
variable {n k : ℕ} {Ω : Type*} [MeasurableSpace Ω]
local notation "J" => Fin (n+1)

/-- Operator ball, using squared Euclidean lengths of column combinations. -/
def opBall (w : Ambient n) : Prop :=
  ∀ v : J → ℝ, (∑ i : J, (∑ j : J, w (i,j) * v j)^2) ≤ ∑ j : J, (v j)^2

lemma op_to_frob {w : Ambient n} (hw : opBall w) : ‖w‖ ≤ √(dim n) := by
  apply le_sqrt_of_sq_le
  rw [EuclideanSpace.real_norm_sq_eq,Fintype.sum_prod_type,sum_comm]
  have e (j : J) : ∑ i : J, w (i,j)^2 ≤ 1 := by
    simpa [ite_pow] using hw (fun l => if l = j then 1 else 0)
  simpa [dim] using sum_le_sum (s:=univ) (fun j _ => e j)

def correctScale (q : Policy (Ambient n)) : Policy (Ambient n) where
  query j h := (√(dim n))⁻¹ • q.query j h
  meas j := (q.meas j).const_smul ((√(dim n))⁻¹)

theorem raw_answers (q : Policy (Ambient n)) (x : Input n) (j : ℕ) :
    (play (correctScale q) j).hist (white n x) = (play q j).hist (vec x) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [play_answer,play_answer,ih]
    have eq : white n x = √(dim n) • vec x := rfl
    simp only [correctScale,eq,real_inner_smul_left,real_inner_smul_right,
      mul_inv_cancel_left₀ (sqrt_pos.mpr (dim_pos n)).ne']
    rfl

def rawGain (q : Policy (Ambient n)) (W : Answers k → Ambient n) (x : Input n) :=
  ⟪W ((play q k).hist (vec x)),vec x⟫_ℝ

structure RawPolicy (n k : ℕ) (Ω : Type*) [MeasurableSpace Ω] where
  query : Ω → Policy (Ambient n)
  choice : Ω → Answers k → Ambient n
  measurable : ∀ w, Measurable (choice w)
  contract : ∀ w h, opBall (choice w h)
  joint : Measurable (fun z : Ω × Input n => rawGain (query z.1) (choice z.1) z.2)

def liftRaw (P : RawPolicy n k Ω) : Strategy n k Ω where
  query w := correctScale (P.query w)
  choice := P.choice
  measurable := P.measurable
  bound w h := op_to_frob (P.contract w h)
  joint := by simpa only [gain,raw_answers,rawGain] using P.joint

variable (ν : Measure Ω) [IsProbabilityMeasure ν]

def rawRegret (P : RawPolicy n k Ω) (x : Input n) :=
  ∫ w, 1 - rawGain (P.query w) (P.choice w) x / (dim n * nucMean x) ∂ν

lemma raw_expected (P : RawPolicy n k Ω) (x : Input n) :
    rawRegret ν P x = 1 - avg ν (liftRaw P) x / nucMean x := by
  have h : Integrable (fun w => payoff (liftRaw P) w x) ν := by
    have hm := (liftRaw P).joint.comp (measurable_id.prodMk (measurable_const (a:=x)))
    exact (integrable_const (√(energySq x))).mono' (hm.div_const _).aestronglyMeasurable
      (ae_of_all _ fun w => payoff_bound _ w x)
  rw [avg,← integral_div,← show (∫ _ : Ω, (1:ℝ) ∂ν) = 1 by simp]
  rw [← integral_sub (integrable_const _) (h.div_const _)]
  simp only [payoff,liftRaw,gain,raw_answers,div_mul_eq_div_div,rawRegret,rawGain]

/-- Dimension threshold independent of the seed law and of the policy, including
its unwhitened adaptive probes. The hard input may depend on the policy. -/
theorem hard_input {u ε c : ℝ} (hu : 0 ≤ u) (he : 0 < ε)
    (hc : c ∈ Set.Icc (0:ℝ) 1) (hgap : √u < c * alpha) :
    ∀ᶠ m : ℕ in atTop, ∀ (Ξ : Type*) [MeasurableSpace Ξ] (μ : Measure Ξ)
      [IsProbabilityMeasure μ] (P : RawPolicy m (budget u m) Ξ),
      ∃ x ∈ scaledClass m ε, 1 - c < rawRegret μ P x := by
  let η := (c*alpha - √u)/4
  have hη : 0 < η := by unfold η; linarith
  have hw : √u + 2*η < c*alpha := by unfold η; linarith
  have ht : ∀ᶠ m in atTop, Exceptional (scaledClass m ε) (η^2) :=
    typical_class he _ (by positivity)
  filter_upwards [ht,(gaussian_nuclear_mean.const_mul c).eventually (lt_mem_nhds hw)]
    with m hm hmean
  intro Ξ _ μ _ P
  by_contra! h
  have wins : ∀ x ∈ scaledClass m ε, c * nucMean x ≤ avg μ (liftRaw P) x := by
    intro x hx
    have hl := h x hx
    rw [raw_expected] at hl
    exact (le_div_iff₀ hx.1).mp (by linarith)
  exact (not_le_of_gt hmean) ((typical_bound μ (liftRaw P) _ hc hη hm wins).trans
    (add_le_add_left (budget_le hu m) (2*η)))

/-- No constant larger than 3π/8 is achievable uniformly at low budget. -/
theorem low_budget_converse {C : ℝ} (hC : 3 * π / 8 < C) :
    ∀ᶠ u : ℝ in 𝓝[>] 0, ∀ ε : ℝ, 0 < ε →
    ∀ᶠ m : ℕ in atTop, ∀ (Ξ : Type*) [MeasurableSpace Ξ] (μ : Measure Ξ)
      [IsProbabilityMeasure μ] (P : RawPolicy m (budget u m) Ξ),
      ∃ x ∈ scaledClass m ε, 1 - C * √u < rawRegret μ P x := by
  have hpos : 0 < C := lt_trans (by positivity) hC
  have hc : 1 < C * alpha := by
    unfold alpha
    rw [← mul_div_assoc,lt_div_iff₀ (by positivity)]
    linarith
  have h : Tendsto (fun u : ℝ => C * √u) (𝓝[>] 0) (𝓝 0) := by
    simpa using ((continuous_sqrt.tendsto 0).const_mul C).mono_left
      (nhdsWithin_le_nhds (s:=Set.Ioi 0))
  filter_upwards [self_mem_nhdsWithin, h.eventually (gt_mem_nhds zero_lt_one)] with u hu hu'
  have hu0 : 0 < u := hu
  intro ε he
  refine hard_input hu0.le he ⟨by positivity,hu'.le⟩ ?_
  nlinarith [mul_lt_mul_of_pos_left hc (sqrt_pos.mpr hu0)]

end
end Polar

#print axioms Polar.op_to_frob
#print axioms Polar.raw_answers
#print axioms Polar.raw_expected
#print axioms Polar.hard_input
#print axioms Polar.low_budget_converse
