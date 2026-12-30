import Paper.Model

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem pureLDP_iff_approxLDP_zero (Q : Channel T) (ε : ℝ) :
    PureLDP Q ε ↔ ApproxLDP Q ε 0 := by
  constructor
  · intro h x x' event
    rw [add_zero, Finset.mul_sum]
    exact Finset.sum_le_sum fun y _ => h x x' y
  · intro h x x' y
    simpa using h x x' {y}

theorem maskWith_comm (x y : Row T) : maskWith x y = maskWith y x := by
  funext t
  unfold maskWith
  rw [Bool.xor_comm (x t) (y t)]

theorem sign_maskWith (x y : Row T) (t : Fin T) :
    sign (maskWith x y t) = sign (x t) * sign (y t) := by
  unfold maskWith
  cases x t <;> cases y t <;> norm_num [sign]

theorem MaskLaw.uniformOutputDensity_channel (q : MaskLaw T) (y : Row T) :
    uniformOutputDensity q.channel y = 1 := by
  have hm : ∑ x, q.channel.weight x y = 1 := by
    calc
      ∑ x, q.channel.weight x y = ∑ x, q.channel.weight y x := by
        apply Finset.sum_congr rfl
        intro x _
        exact congrArg q.weight (maskWith_comm x y)
      _ = 1 := q.channel.mass y
  have hc : (Fintype.card (Row T) : ℝ) ≠ 0 := by
    exact_mod_cast (Fintype.card_ne_zero : Fintype.card (Row T) ≠ 0)
  rw [uniformOutputDensity, uniformAverage, hm, mul_one_div, div_self hc]

noncomputable def MaskLaw.gain (q : MaskLaw T) (t : Fin T) : ℝ :=
  ∑ u, q.weight u * sign (u t)

theorem MaskLaw.channel_mean (q : MaskLaw T) (x : Row T) (t : Fin T) :
    ∑ y, q.channel.weight x y * sign (y t) = q.gain t * sign (x t) := by
  classical
  let e := maskEquiv x
  rw [← Fintype.sum_equiv e
    (fun u => q.channel.weight x (e u) * sign (e u t))
    (fun y => q.channel.weight x y * sign (y t)) (fun _ => rfl)]
  have h (u : Row T) : q.channel.weight x (e u) = q.weight u :=
    congrArg q.weight (maskWith_involutive x u)
  simp only [h]
  change ∑ u, q.weight u * sign (maskWith x u t) = _
  simp only [sign_maskWith, MaskLaw.gain, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro u _
  ring

theorem MaskLaw.channel_calibrated_iff (q : MaskLaw T) (μ : Fin T → ℝ) :
    Calibrated q.channel μ ↔ ∀ t, 0 < μ t ∧ q.gain t = μ t := by
  constructor
  · intro h t
    refine ⟨(h t).1, ?_⟩
    have hm := (h t).2 (fun _ => true)
    rw [q.channel_mean] at hm
    simpa [sign] using hm
  · intro h t
    exact ⟨(h t).1, fun x => (q.channel_mean x t).trans (by rw [(h t).2])⟩

theorem MaskLaw.channel_pureLDP_iff (q : MaskLaw T) (ε : ℝ) :
    PureLDP q.channel ε ↔ ∀ u u', q.weight u ≤ Real.exp ε * q.weight u' := by
  constructor
  · intro h u u'
    let y : Row T := fun _ => true
    have h' := h (maskWith y u) (maskWith y u') y
    change q.weight (maskWith (maskWith y u) y) ≤
      Real.exp ε * q.weight (maskWith (maskWith y u') y) at h'
    rwa [maskWith_comm (maskWith y u) y, maskWith_comm (maskWith y u') y,
      maskWith_involutive y u, maskWith_involutive y u'] at h'
  · intro h x x' y
    exact h (maskWith x y) (maskWith x' y)

def signOfCounts (k : Counts n T) : Fin T → ℤ :=
  fun t => 2 * ((k t).val : ℤ) - (n : ℤ)

theorem signOfCounts_injective : Function.Injective (@signOfCounts n T) := by
  intro k k' h
  funext t
  apply Fin.ext
  have ht := congrFun h t
  unfold signOfCounts at ht
  omega

theorem signOfCounts_counts (x : Matrix n T) : signOfCounts (counts x) = signSums x := by
  funext t
  simp [signOfCounts, signSums_eq_countPos]

/-- Every count-based decision can be written as a decision on sign sums. -/
theorem exists_signDecision (d : Counts n T → ℝ) :
    ∃ f : (Fin T → ℤ) → ℝ, ∀ x : Matrix n T, f (signSums x) = d (counts x) := by
  let inv := Function.invFun (@signOfCounts n T)
  have hi := Function.leftInverse_invFun (@signOfCounts_injective n T)
  refine ⟨fun s => d (inv s), ?_⟩
  intro x
  exact congrArg d ((congrArg inv (signOfCounts_counts x).symm).trans (hi (counts x)))

noncomputable def clip (z : ℝ) : ℝ := min 1 (max 0 z)

theorem clip_mem_Icc (z : ℝ) : clip z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_min (by norm_num) (le_max_left _ _), min_le_left _ _⟩

theorem clip_sq_le (z p : ℝ) (hp : p ∈ Set.Icc (0 : ℝ) 1) :
    (clip z - p) ^ 2 ≤ (z - p) ^ 2 := by
  have hd : |clip z - p| ≤ |z - p| := by
    have h0 := hp.1
    have h1 := hp.2
    rcases le_total 0 z with hz | hz
    · rcases le_total z 1 with hz' | hz'
      · simp only [clip, max_eq_right hz, min_eq_right hz', le_refl]
      · rw [clip, max_eq_right hz, min_eq_left hz', abs_of_nonneg (sub_nonneg.mpr h1),
          abs_of_nonneg (sub_nonneg.mpr (h1.trans hz'))]
        exact sub_le_sub_right hz' _
    · rw [clip, max_eq_left hz, min_eq_right (by norm_num : (0 : ℝ) ≤ 1),
        abs_of_nonpos (sub_nonpos.mpr h0), abs_of_nonpos (sub_nonpos.mpr (hz.trans h0))]
      linarith
  exact sq_le_sq.mpr hd

theorem loss_clipped_le (Q : Channel T) (x : Matrix n T) (t : Fin T) (d : Counts n T → ℝ) :
    loss Q x t (fun k => clip (d k)) ≤ loss Q x t d := by
  unfold loss expect
  apply Finset.sum_le_sum
  intro k _
  exact mul_le_mul_of_nonneg_left
    (clip_sq_le _ _ ⟨fractionPos_nonneg x t, fractionPos_le_one x t⟩)
    (releaseMass_nonneg Q x k)

noncomputable def admissibleChannels (n T : ℕ) (ε δ : ℝ) : Set (Channel T) :=
  {Q | PureLDP Q ε ∧ (∃ μ, Calibrated Q μ) ∧ D Q n ≤ δ}

noncomputable def admissibleRegularChannels (n T : ℕ) (ε δ γ B : ℝ) : Set (Channel T) :=
  {Q | Q ∈ admissibleChannels n T ε δ ∧ Regular Q γ B}

noncomputable def optimalCoordinateRisk (n T : ℕ) (ε δ : ℝ) : ℝ :=
  sInf (coordinateRisk n '' admissibleChannels n T ε δ)

noncomputable def optimalRegularJointRisk (n T : ℕ) (ε δ γ B : ℝ) : ℝ :=
  sInf (jointRisk n '' admissibleRegularChannels n T ε δ γ B)

end Paper