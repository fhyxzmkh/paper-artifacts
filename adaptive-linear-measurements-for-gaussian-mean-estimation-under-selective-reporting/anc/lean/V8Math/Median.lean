import V8Math.Band

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology Real
set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace V8.RealModel
noncomputable section

variable {lo hi : ℝ} {P : Measure ℝ} [IsProbabilityMeasure P] {g : ℝ → ℝ}

private theorem below_half {m : ℝ}
    (h : ∀ a < m, P.real {x | g x ≤ a} ≤ 1/2) :
    P.real {x | g x < m} ≤ 1/2 := by
  obtain ⟨u,hu,hlt,ht⟩ := exists_seq_strictMono_tendsto m
  let A (i : ℕ) := {x | g x ≤ u i}
  have hm : Monotone A := fun _ _ h _ hg => le_trans hg (hu.monotone h)
  have hA : (⋃ i, A i) = {x | g x < m} := by
    ext x; rw [mem_iUnion]
    constructor
    · rintro ⟨i,hi⟩
      exact lt_of_le_of_lt hi (hlt i)
    · intro hx
      obtain ⟨i,hi⟩ := (ht.eventually (lt_mem_nhds hx)).exists
      exact ⟨i,le_of_lt hi⟩
  have lim := (ENNReal.tendsto_toReal (measure_ne_top P _)).comp
    (tendsto_measure_iUnion_atTop (μ:=P) hm)
  rw [← hA]
  exact le_of_tendsto lim (Eventually.of_forall fun i => h _ (hlt i))

/-- A median exists without any non-atomicity assumption on the encoder output. -/
theorem bit_median (mg : Measurable g) (hg : ∀ x, g x ∈ Icc lo hi)
    (P : Measure ℝ) [IsProbabilityMeasure P] :
    ∃ m : ℝ, P.real {x | g x < m} ≤ 1/2 ∧ P.real {x | m < g x} ≤ 1/2 := by
  let S := {a : ℝ | 1/2 ≤ P.real {x | g x ≤ a}}
  have ne : S.Nonempty := by
    refine ⟨hi,?_⟩
    have e : {x | g x ≤ hi} = univ := eq_univ_iff_forall.mpr fun x => (hg x).2
    change 1/2 ≤ P.real {x | g x ≤ hi}
    rw [e,probReal_univ]; norm_num
  have lb : BddBelow S := by
    refine ⟨lo,?_⟩
    intro a ha
    by_contra! h
    have e : {x | g x ≤ a} = ∅ :=
      eq_empty_iff_forall_notMem.mpr (fun x hx => (not_le.mpr (h.trans_le (hg x).1)) hx)
    change 1/2 ≤ P.real {x | g x ≤ a} at ha
    rw [e] at ha
    norm_num at ha
  refine ⟨sInf S,below_half (fun a ha => ?_),?_⟩
  · by_contra! hh
    exact (not_le.mpr ha) (csInf_le lb (show a ∈ S from hh.le))
  have hi (a : ℝ) (ha : a < -sInf S) : P.real {x | -g x ≤ a} ≤ 1/2 := by
    obtain ⟨b,hb,hba⟩ := exists_lt_of_csInf_lt ne (show sInf S < -a by linarith)
    have sub : {x | -g x ≤ a} ⊆ {x | g x ≤ b}ᶜ := by
      intro x hx hh
      change -g x ≤ a at hx
      change g x ≤ b at hh
      linarith
    apply (measureReal_mono (μ:=P) sub).trans
    rw [probReal_compl_eq_one_sub (measurableSet_le mg measurable_const)]
    change 1/2 ≤ P.real {x | g x ≤ b} at hb
    linarith
  simpa only [neg_lt_neg_iff] using below_half (g:=fun x => -g x) hi

private theorem tie_weight {l r : ℝ} (hl : l ≤ 1/2) (hr : r ≤ 1/2) :
    ∃ c : ℝ, |c| ≤ 1 ∧ c+(1-c)*r-(1+c)*l = 0 := by
  by_cases h : 0 < 1-l-r
  · refine ⟨(l-r)/(1-l-r),?_,?_⟩
    · rw [abs_le,le_div_iff₀ h,div_le_iff₀ h]
      constructor <;> linarith
    · field_simp; ring
  exact ⟨0,by norm_num,by linarith⟩

/-- A dual certificate for the median, with the tie mass assigned explicitly. -/
theorem median_dual (P : Measure ℝ) [IsProbabilityMeasure P]
    (mg : Measurable g) (hg : ∀ x, g x ∈ Icc lo hi) :
    ∃ (m : ℝ) (u : ℝ → ℝ), Measurable u ∧ (∀ x, |u x| ≤ 1) ∧
      (∫ x, u x ∂P) = 0 ∧ (∀ x, u x * (g x-m) = |g x-m|) := by
  obtain ⟨m,hl,hr⟩ := bit_median mg hg P
  let A := {x | g x < m}
  let B := {x | m < g x}
  have ma : MeasurableSet A := measurableSet_lt mg measurable_const
  have mb : MeasurableSet B := measurableSet_lt measurable_const mg
  obtain ⟨c,hc,he⟩ := tie_weight hl hr
  let u (x : ℝ) := c + B.indicator (fun _ => 1-c) x - A.indicator (fun _ => 1+c) x
  have spec (x : ℝ) : |u x| ≤ 1 ∧ u x * (g x-m) = |g x-m| := by
    rcases lt_trichotomy (g x) m with h|h|h
    · have e : u x = -1 := by simp [u,A,B,Set.indicator,h,not_lt.mpr h.le]
      rw [e,abs_of_neg (sub_neg.mpr h)]; simp
    · have e : u x = c := by simp [u,A,B,Set.indicator,h]
      simp [e,h,hc]
    · have e : u x = 1 := by simp [u,A,B,Set.indicator,h,not_lt.mpr h.le]
      rw [e,abs_of_pos (sub_pos.mpr h)]; simp
  refine ⟨m,u,(measurable_const.add (measurable_const.indicator mb)).sub
    (measurable_const.indicator ma),fun x => (spec x).1,?_,fun x => (spec x).2⟩
  have ib : Integrable (fun x => c + B.indicator (fun _ => 1-c) x) P :=
    (integrable_const c).add ((integrable_const _).indicator mb)
  unfold u
  rw [integral_sub ib ((integrable_const _).indicator ma),
    integral_add (integrable_const _) ((integrable_const _).indicator mb),
    integral_indicator mb,integral_indicator ma,setIntegral_const,setIntegral_const,
    integral_const,probReal_univ,one_smul,smul_eq_mul,smul_eq_mul]
  change c+(1-c)*P.real B-(1+c)*P.real A = 0 at he
  linarith

end
end V8.RealModel
