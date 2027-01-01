import FirstSaving
open Filter Topology Module
open scoped Classical
noncomputable section
namespace Certificate
variable {I E K V S A : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype S] [Fintype A]

/-- Cut the circular order immediately before the pivot, so the pivot is
first. Moving the prefix to the end flips exactly the crossing pairs. -/
def cutCmp (f : V → ℝ) (v i j : V) : ℝ :=
  cmp f i j - 2 * ((if f i < f v then (1:ℝ) else 0) - (if f j < f v then 1 else 0))

omit [Fintype V] in
theorem reverse_cmp (f : V → ℝ) (i j : V) :
    cmp (-f) i j = -cmp f i j := by
  simp only [cmp,Pi.neg_apply,neg_lt_neg_iff]
  split_ifs <;> linarith

omit [Fintype V] in
theorem cut_diff (f : V → ℝ) (v i j : V) :
    cutCmp f v i j - cutCmp (-f) v i j = 2 * tri f i j v := by
  have p (i : V) :
      (if f i < f v then (1:ℝ) else 0) - (if f v < f i then 1 else 0) = cmp f i v := by
    unfold cmp
    split_ifs <;> linarith
  simp only [cutCmp,reverse_cmp,Pi.neg_apply,neg_lt_neg_iff,tri,← p i,← p j]
  ring

/-- A support design with the required triple frequencies and pair
omission frequencies. Weights include the common scaling of the contrast. -/
structure Design (V S : Type) [Fintype V] [Fintype S] (k s : ℝ) where
  size : (Fintype.card V:ℝ) = k
  dense : 3 ≤ k-s
  showSet : S → Finset V
  p : S → ℝ
  pos : ∀ t, 0 ≤ p t
  count3 : ∀ i j v, i ≠ j → v ≠ i → v ≠ j →
    (∑ t, if i ∈ showSet t ∧ j ∈ showSet t ∧ v ∈ showSet t then p t else 0) =
      (k-s-1)*(k-s-2)
  count0 : ∀ i j, i ≠ j →
    (∑ t, if i ∉ showSet t ∧ j ∉ showSet t then (showSet t).card * p t else 0) ≤
      (k-2)*s*(s-1)

variable {k s : ℝ} {D : Instance I E K} {l r : E → V}

/-- Actual reports indexed by support, order and pivot. Q records
comparisons in the transformed internal order. The two directions of
rotation give the same multiset of ranks for every label. -/
structure Ballots (D : Instance I E K) (l r : E → V) (B : Design V S k s) where
  distinct : ∀ e, l e ≠ r e
  balanced : ∀ x ∈ D.W, ∀ g : V → ℝ, pairing x (fun e => g (l e) - g (r e)) = 0
  Q : Vec I →ₗ[ℝ] Vec E
  freePart : ∀ u, table D.M u = 0 → table D.H u = Q u
  ballot : (V → ℝ) → S → V → I
  mask : ∀ f, Function.Injective f → ∀ t v, v ∈ B.showSet t → ∀ e,
    D.y e (ballot f t v) = 0 ↔ l e ∉ B.showSet t ∧ r e ∉ B.showSet t
  internal : ∀ f, Function.Injective f → ∀ t v, v ∈ B.showSet t → ∀ e,
    Q (Pi.single (ballot f t v) 1) e =
      if l e ∈ B.showSet t ∧ r e ∈ B.showSet t then cutCmp f v (l e) (r e) else 0
  marginals : ∀ f, Function.Injective f → ∀ t,
    ∑ v ∈ B.showSet t, col D.M (ballot f t v) =
    ∑ v ∈ B.showSet t, col D.M (ballot (-f) t v)

variable {B : Design V S k s} (C : Ballots D l r B)

def mixture (C : Ballots D l r B) (f : V → ℝ) (t : S) : Vec I :=
  (B.p t / 2) • ∑ v ∈ B.showSet t,
    ((Pi.single (C.ballot f t v) 1 : Vec I) - Pi.single (C.ballot (-f) t v) 1)


omit [Fintype E] in
theorem exposure_unit (y : E → Vec I) (e : E) (i : I) :
    exposure y (Pi.single i 1) e = if y e i = 0 then 1 else 0 := by
  unfold exposure
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ h; simp [Pi.single_eq_of_ne h]
  · simp

omit [Fintype E] in
theorem exposure_diff (y : E → Vec I) (e : E) (u v : Vec I) :
    exposure y (u-v) e ≤ exposure y u e + exposure y v e := by
  unfold exposure
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.sub_apply]
  split
  · exact abs_sub _ _
  · simp

omit [Fintype E] in
theorem exposure_comb {J : Type} (y : E → Vec I) (e : E) (t : Finset J) (a : ℝ)
    (ha : 0 ≤ a) (u : J → Vec I) :
    exposure y (a • ∑ j ∈ t, u j) e ≤ a * ∑ j ∈ t, exposure y (u j) e := by
  unfold exposure
  rw [Finset.sum_comm (s := t),Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i _
  rw [Pi.smul_apply,smul_eq_mul,Finset.sum_apply,abs_mul,abs_of_nonneg ha]
  by_cases h : y e i = 0
  · simp only [h,ite_true]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) ha
  · simp [h]

theorem mixture_free {f : V → ℝ} (hf : Function.Injective f) (t : S) :
    table D.M (mixture C f t) = 0 := by
  simp only [mixture,map_smul,map_sum,map_sub,table_col,Finset.sum_sub_distrib,
    C.marginals f hf t,sub_self,smul_zero]

theorem mixture_response {f : V → ℝ} (hf : Function.Injective f) (t : S) (e : E) :
    table D.H (mixture C f t) e = ∑ v,
      (if l e ∈ B.showSet t ∧ r e ∈ B.showSet t ∧ v ∈ B.showSet t then B.p t else 0)
        * tri f (l e) (r e) v := by
  have hn : Function.Injective (-f) := fun i j h => hf (neg_injective h)
  rw [C.freePart _ (mixture_free C hf t)]
  simp only [mixture,map_smul,map_sum,map_sub,Pi.smul_apply,smul_eq_mul,Finset.sum_apply,
    Pi.sub_apply,Finset.mul_sum]
  symm
  rw [← Finset.sum_subset (Finset.subset_univ (B.showSet t)) (by intro v _ hv; simp [hv])]
  apply Finset.sum_congr rfl
  intro v hv
  rw [C.internal f hf t v hv,C.internal (-f) hn t v hv]
  by_cases h : l e ∈ B.showSet t ∧ r e ∈ B.showSet t
  · simp only [hv,and_true,h,ite_true,cut_diff]; ring
  · simp [hv,h]


theorem mixture_exposure {f : V → ℝ} (hf : Function.Injective f) (e : E) :
    ∑ t, exposure D.y (mixture C f t) e ≤ (k-2)*s*(s-1) := by
  have hn : Function.Injective (-f) := fun i j h => hf (neg_injective h)
  apply le_trans _ (B.count0 _ _ (C.distinct e))
  apply Finset.sum_le_sum
  intro t _
  let d := if l e ∉ B.showSet t ∧ r e ∉ B.showSet t then (1:ℝ) else 0
  have ht := B.pos t
  unfold mixture
  apply (exposure_comb _ _ _ _ (by positivity) _).trans
  apply le_trans (b := (B.p t / 2) * ∑ _v ∈ B.showSet t, (d+d))
  · apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply Finset.sum_le_sum
    intro v hv
    apply (exposure_diff _ _ _ _).trans
    simp [d,exposure_unit,C.mask f hf t v hv,C.mask (-f) hn t v hv]
  · rw [Finset.sum_const,nsmul_eq_mul]
    unfold d
    split <;> apply le_of_eq <;> ring

def rotations (C : Ballots D l r B) : RotationData D l r S k s where
  size := B.size
  dense := B.dense
  balanced := C.balanced
  weight := fun t e v =>
    if l e ∈ B.showSet t ∧ r e ∈ B.showSet t ∧ v ∈ B.showSet t then B.p t else 0
  triples := fun e v => B.count3 _ _ v (C.distinct e)
  rotate := fun f hf => ⟨mixture C f,mixture_free C hf,mixture_response C hf,mixture_exposure C hf⟩

theorem obstruction_from_ballots {a : ℝ} (ha : a^4 < 2/Real.pi) :
    ∃ b : ℝ, a^2 < b ∧ b < Real.sqrt (2/Real.pi) ∧
    ∀ᶠ k : ℝ in atTop, ∀ {I E K V S : Type} [Fintype I] [Fintype E] [Fintype V] [Fintype S]
      {D : Instance I E K} {l r : E → V} {s : ℝ} {B : Design V S k s},
      0 ≤ s → s ≤ a * boundary k → Ballots D l r B →
      WeightedOrders D l r k b → ExactRank D := by
  obtain ⟨b,hb,hb',hg⟩ := first_saving_lower ha
  refine ⟨b,hb,hb',?_⟩
  filter_upwards [hg] with k h
  intro I E K V S _ _ _ _ D l r s B hs hsk C hβ
  exact h hs hsk (rotations C) hβ

#print axioms obstruction_from_ballots

end Certificate