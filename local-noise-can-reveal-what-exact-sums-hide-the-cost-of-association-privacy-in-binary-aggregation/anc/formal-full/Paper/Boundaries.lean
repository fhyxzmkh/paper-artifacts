import Paper.Intro
import Paper.Feedback
import Paper.Experiment

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

theorem D_mem_unitInterval (Q : Channel T) (n : ℕ) : D Q n ∈ Set.Icc (0 : ℝ) 1 := by
  obtain ⟨x, x', _, hD⟩ := D_attained Q n
  rw [hD]
  exact ⟨TV_nonneg _ _, TV_le_one_of_mass _ _ (releaseMass_nonneg Q x) (releaseMass_nonneg Q x')
    (releaseMass_sum Q x) (releaseMass_sum Q x')⟩

theorem MaskLaw.weight_pos_of_channel_pureLDP (q : MaskLaw T) (ε : ℝ) (h : PureLDP q.channel ε)
    (v : Row T) : 0 < q.weight v := by
  by_contra! hn
  have hz := le_antisymm hn (q.nonneg v)
  have hall (u : Row T) : q.weight u = 0 := by
    have hu := (q.channel_pureLDP_iff ε).1 h u v
    rw [hz, mul_zero] at hu
    exact le_antisymm hu (q.nonneg u)
  have hm := q.mass
  simp [hall] at hm

noncomputable def MaskLaw.minWeight (q : MaskLaw T) : ℝ := ⨅ v, q.weight v
noncomputable def MaskLaw.maxWeight (q : MaskLaw T) : ℝ := ⨆ v, q.weight v

theorem MaskLaw.pureLDP_iff_weight_extrema (q : MaskLaw T) (ε : ℝ) :
    PureLDP q.channel ε ↔ 0 < q.minWeight ∧ q.maxWeight / q.minWeight ≤ Real.exp ε := by
  have hr : (Set.range q.weight).Nonempty := Set.range_nonempty _
  have hf := Set.finite_range q.weight
  obtain ⟨v, hv⟩ := hr.csInf_mem hf
  obtain ⟨u, hu⟩ := hr.csSup_mem hf
  constructor
  · intro h
    change q.weight u = q.maxWeight at hu
    change q.weight v = q.minWeight at hv
    have hp : 0 < q.minWeight := by
      rw [← hv]
      exact q.weight_pos_of_channel_pureLDP ε h v
    refine ⟨hp, (div_le_iff₀ hp).2 ?_⟩
    rw [← hu, ← hv]
    exact (q.channel_pureLDP_iff ε).1 h u v
  · rintro ⟨hp, hb⟩
    apply (q.channel_pureLDP_iff ε).2
    intro x y
    exact (le_ciSup hf.bddAbove x).trans (((div_le_iff₀ hp).1 hb).trans
      (mul_le_mul_of_nonneg_left (ciInf_le hf.bddBelow y) (Real.exp_nonneg ε)))

noncomputable def truthfulChannel (T : ℕ) : Channel T where
  weight x y := open scoped Classical in if x = y then 1 else 0
  nonneg x y := by split <;> norm_num
  mass x := by classical simp

theorem truthfulChannel_not_pureLDP (t : Fin T) (ε : ℝ) :
    ¬ PureLDP (truthfulChannel T) ε := by
  intro h
  let x : Row T := fun _ => true
  let y : Row T := fun _ => false
  have he : y ≠ x := by
    intro he
    have ht := congrFun he t
    simp [x, y] at ht
  have hn : (1 : ℝ) ≤ 0 := by simpa [truthfulChannel, he] using h x y x
  linarith

theorem truthfulChannel_D_eq_zero (n T : ℕ) : D (truthfulChannel T) n = 0 := by
  classical
  have hweight (x y : Matrix n T) : outputWeight (truthfulChannel T) x y =
      if x = y then 1 else 0 := by
    by_cases he : x = y
    · subst y
      simp [outputWeight, truthfulChannel]
    · have hi : ∃ i, x i ≠ y i := by
        by_contra! h
        exact he (funext h)
      obtain ⟨i, hi⟩ := hi
      rw [ite_eq_right he]
      exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  have hr (x : Matrix n T) (k : Counts n T) : releaseMass (truthfulChannel T) x k =
      if counts x = k then 1 else 0 := by
    simp only [releaseMass, hweight]
    have hh (y : Matrix n T) : (if counts y = k then (if x = y then (1 : ℝ) else 0) else 0) =
        if y = x then (if counts x = k then 1 else 0) else 0 := by
      by_cases he : y = x
      · subst y
        simp
      · simp [he, Ne.symm he]
    simp only [hh, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  exact (D_eq_zero_iff (truthfulChannel T) n).2 fun x y he => funext fun k => by
    simp only [hr, he]

noncomputable def pathMaskCorrespondence (a b : FeedbackRule n T) (k : Counts n T) :
    Matrix n T ≃ Matrix n T :=
  ((maskMatrix_involutive (rawOnPath a k)).toPerm _).trans
    ((maskMatrix_involutive (rawOnPath b k)).toPerm _)

theorem pathMaskCorrespondence_preserves_path (a b : FeedbackRule n T)
    (k : Counts n T) (u : Matrix n T) :
    transcript b (pathMaskCorrespondence a b k u) = k ↔ transcript a u = k := by
  simp only [transcript_eq_iff_counts_onPath, pathMaskCorrespondence, Equiv.trans_apply]
  change counts (maskMatrix (rawOnPath b k)
    (maskMatrix (rawOnPath b k) (maskMatrix (rawOnPath a k) u))) = k ↔
      counts (maskMatrix (rawOnPath a k) u) = k
  rw [maskMatrix_involutive (rawOnPath b k)]

theorem pathMaskCorrespondence_agrees_other_users (a b : FeedbackRule n T)
    (i : Fin n) (h : NeighboringRules a b i) (k : Counts n T) (u : Matrix n T)
    (j : Fin n) (hj : j ≠ i) : pathMaskCorrespondence a b k u j = u j := by
  have hrow : rawOnPath a k j = rawOnPath b k j := funext fun t => h t (publicPrefix k t) j hj
  change maskWith (rawOnPath b k j) (maskWith (rawOnPath a k j) (u j)) = u j
  rw [hrow, maskWith_involutive]

end Paper