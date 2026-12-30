import Paper.ReleaseBridge
import Paper.Intro
import Mathlib.Order.Interval.Finset.Fin

set_option autoImplicit false

namespace Paper

variable {n T : ℕ}

/-- At column t a rule can read only the previously published counts. -/
abbrev FeedbackRule (n T : ℕ) :=
  (t : Fin T) → (Fin t.val → Fin (n + 1)) → Fin n → Bool

def publicPrefix (k : Counts n T) (t : Fin T) : Fin t.val → Fin (n + 1) :=
  fun s => k ⟨s.val, s.isLt.trans t.isLt⟩

def rawOnPath (a : FeedbackRule n T) (k : Counts n T) : Matrix n T :=
  fun i t => a t (publicPrefix k t) i

def binaryCount (v : Fin n → Bool) : Fin (n + 1) :=
  ⟨(Finset.univ.filter fun i => v i = true).card,
    Nat.lt_succ_of_le (by simpa using Finset.card_filter_le Finset.univ (fun i => v i = true))⟩

def staticRule (x : Matrix n T) : FeedbackRule n T := fun t _ i => x i t

@[simp] theorem rawOnPath_static (x : Matrix n T) (k : Counts n T) :
    rawOnPath (staticRule x) k = x := rfl

/-- The released count is computed from the rule evaluated on the public prefix. -/
def transcript (a : FeedbackRule n T) (u : Matrix n T) (t : Fin T) : Fin (n + 1) :=
  binaryCount (fun i => Bool.xor (Bool.xor
    (a t (fun s => transcript a u ⟨s.val, s.isLt.trans t.isLt⟩) i) (u i t)) true)
termination_by t.val
decreasing_by exact s.isLt

def maskMatrix (x u : Matrix n T) : Matrix n T := fun i => maskWith (x i) (u i)

theorem maskMatrix_involutive (x : Matrix n T) : Function.Involutive (maskMatrix x) := by
  intro u
  funext i
  exact maskWith_involutive (x i) (u i)

theorem transcript_apply (a : FeedbackRule n T) (u : Matrix n T) (t : Fin T) :
    transcript a u t = counts (maskMatrix (rawOnPath a (transcript a u)) u) t := by
  rw [transcript]
  rfl

theorem transcript_eq_iff_counts_onPath (a : FeedbackRule n T) (u : Matrix n T)
    (k : Counts n T) : transcript a u = k ↔ counts (maskMatrix (rawOnPath a k) u) = k := by
  constructor
  · intro h
    funext t
    rw [← h, ← transcript_apply]
  · intro h
    have hp : ∀ j : ℕ, ∀ t : Fin T, t.val = j → transcript a u t = k t := by
      intro j
      induction j using Nat.strong_induction_on with
      | ind j ih =>
        intro t ht
        have e : publicPrefix (transcript a u) t = publicPrefix k t := by
          funext s
          exact ih s.val (ht ▸ s.isLt) ⟨s.val, s.isLt.trans t.isLt⟩ rfl
        rw [transcript_apply, ← congrFun h t]
        change binaryCount (fun i => Bool.xor (Bool.xor (a t
          (publicPrefix (transcript a u) t) i) (u i t)) true) =
          binaryCount (fun i => Bool.xor (Bool.xor (a t (publicPrefix k t) i) (u i t)) true)
        rw [e]
    exact funext fun t => hp t.val t rfl

noncomputable def maskMatrixWeight (q : MaskLaw T) (u : Matrix n T) : ℝ := ∏ i, q.weight (u i)

noncomputable def transcriptMass (q : MaskLaw T) (a : FeedbackRule n T) (k : Counts n T) : ℝ :=
  open scoped Classical in
  ∑ u : Matrix n T, if transcript a u = k then maskMatrixWeight q u else 0

theorem transcriptMass_eq_releaseMass_path (q : MaskLaw T) (a : FeedbackRule n T) (k : Counts n T) :
    transcriptMass q a k = releaseMass q.channel (rawOnPath a k) k := by
  classical
  let x := rawOnPath a k
  let e := (maskMatrix_involutive x).toPerm (maskMatrix x)
  unfold transcriptMass releaseMass
  refine Fintype.sum_equiv e _ _ ?_
  intro u
  simp only [transcript_eq_iff_counts_onPath]
  change (if counts (maskMatrix x u) = k then maskMatrixWeight q u else 0) =
    (if counts (maskMatrix x u) = k then outputWeight q.channel x (maskMatrix x u) else 0)
  have he : outputWeight q.channel x (maskMatrix x u) = maskMatrixWeight q u := by
    change (∏ i, q.weight (maskMatrix x (maskMatrix x u) i)) = maskMatrixWeight q u
    rw [maskMatrix_involutive x u]
    rfl
  rw [he]

@[simp] theorem transcriptMass_static (q : MaskLaw T) (x : Matrix n T) :
    transcriptMass q (staticRule x) = releaseMass q.channel x := by
  funext k
  rw [transcriptMass_eq_releaseMass_path, rawOnPath_static]

theorem transcriptMass_nonneg (q : MaskLaw T) (a : FeedbackRule n T) (k : Counts n T) :
    0 ≤ transcriptMass q a k := by
  rw [transcriptMass_eq_releaseMass_path]
  exact releaseMass_nonneg _ _ _

@[simp] theorem transcriptMass_sum (q : MaskLaw T) (a : FeedbackRule n T) :
    ∑ k, transcriptMass q a k = 1 := by
  classical
  unfold transcriptMass maskMatrixWeight
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, Finset.mem_univ, ite_true]
  rw [← Fintype.prod_sum]
  simp [q.mass]

/-- A common prefix is one with positive probability under both rules. -/
def ReachablePrefix (q : MaskLaw T) (a : FeedbackRule n T) (t : Fin T)
    (p : Fin t.val → Fin (n + 1)) : Prop :=
  ∃ k : Counts n T, publicPrefix k t = p ∧ 0 < transcriptMass q a k

def SameTotalsOnCommonPrefixes (q : MaskLaw T) (a b : FeedbackRule n T) : Prop :=
  ∀ t p, ReachablePrefix q a t p → ReachablePrefix q b t p →
    binaryCount (a t p) = binaryCount (b t p)

def AllPrefixTotalsEqual (a b : FeedbackRule n T) : Prop :=
  ∀ t p, binaryCount (a t p) = binaryCount (b t p)

theorem AllPrefixTotalsEqual.common (q : MaskLaw T) {a b : FeedbackRule n T}
    (h : AllPrefixTotalsEqual a b) : SameTotalsOnCommonPrefixes q a b :=
  fun t p _ _ => h t p

theorem staticRule_allPrefixTotalsEqual {x y : Matrix n T} (h : counts x = counts y) :
    AllPrefixTotalsEqual (staticRule x) (staticRule y) := by
  intro t _
  exact congrFun h t

theorem rawOnPath_counts_eq {a b : FeedbackRule n T} (h : AllPrefixTotalsEqual a b)
    (k : Counts n T) : counts (rawOnPath a k) = counts (rawOnPath b k) :=
  funext fun t => h t (publicPrefix k t)

def samePrefixTV (q : MaskLaw T) (n : ℕ) : Set ℝ :=
  {v | ∃ a b : FeedbackRule n T, SameTotalsOnCommonPrefixes q a b ∧
    v = TV (transcriptMass q a) (transcriptMass q b)}

theorem samePrefixTV_bddAbove (q : MaskLaw T) (n : ℕ) : BddAbove (samePrefixTV q n) := by
  refine ⟨1, ?_⟩
  rintro _ ⟨a, b, _, rfl⟩
  exact TV_le_one_of_mass _ _ (transcriptMass_nonneg q a) (transcriptMass_nonneg q b)
    (transcriptMass_sum q a) (transcriptMass_sum q b)

private theorem zero_mem_samePrefixTV (q : MaskLaw T) (n : ℕ) : 0 ∈ samePrefixTV q n := by
  let a : FeedbackRule n T := fun _ _ _ => false
  exact ⟨a, a, fun _ _ _ _ => rfl, ((TV_eq_zero_iff _ _).2 rfl).symm⟩

noncomputable def Dfb (q : MaskLaw T) (n : ℕ) : ℝ := sSup (samePrefixTV q n)

theorem D_le_Dfb (q : MaskLaw T) (n : ℕ) : D q.channel n ≤ Dfb q n := by
  apply (D_le_iff _ _ _).2
  intro x y h
  have hm : TV (releaseMass q.channel x) (releaseMass q.channel y) ∈ samePrefixTV q n := by
    refine ⟨staticRule x, staticRule y, (staticRule_allPrefixTotalsEqual h).common q, ?_⟩
    simp only [transcriptMass_static]
  exact le_csSup (samePrefixTV_bddAbove q n) hm

theorem counts_surjective (n T : ℕ) : Function.Surjective (@counts n T) := by
  intro k
  refine ⟨fun i t => decide (i.val < (k t).val), ?_⟩
  funext t
  apply Fin.ext
  change (Finset.univ.filter fun i : Fin n => decide (i.val < (k t).val) = true).card = (k t).val
  have ht : (k t).val ≤ n := Nat.le_of_lt_succ (k t).isLt
  by_cases h : (k t).val = n
  · simp [h, fun i : Fin n => i.isLt]
  · let bound : Fin n := ⟨(k t).val, lt_of_le_of_ne ht h⟩
    have he : (Finset.univ.filter fun i : Fin n => decide (i.val < (k t).val) = true) =
        Finset.Iio bound := by
      ext i
      simp [bound, Fin.lt_def]
    rw [he]
    exact Fin.card_Iio bound

theorem releaseMass_pos_of_weight_pos (Q : Channel T)
    (hQ : ∀ x y, 0 < Q.weight x y) (x : Matrix n T) (k : Counts n T) :
    0 < releaseMass Q x k := by
  classical
  obtain ⟨y, hy⟩ := counts_surjective n T k
  have hpos : 0 < outputWeight Q x y := Finset.prod_pos fun i _ => hQ _ _
  unfold releaseMass
  refine hpos.trans_le ?_
  have h := Finset.single_le_sum
    (s := Finset.univ) (f := fun z : Matrix n T => if counts z = k then outputWeight Q x z else 0)
    (fun z _ => by split <;> simp [outputWeight_nonneg]) (Finset.mem_univ y)
  simpa only [hy, ite_true] using h

theorem transcriptMass_pos_of_weight_pos (q : MaskLaw T) (hq : ∀ u, 0 < q.weight u)
    (a : FeedbackRule n T) (k : Counts n T) : 0 < transcriptMass q a k := by
  rw [transcriptMass_eq_releaseMass_path]
  exact releaseMass_pos_of_weight_pos q.channel (fun _ _ => hq _) _ _

theorem reachablePrefix_of_weight_pos (q : MaskLaw T) (hq : ∀ u, 0 < q.weight u)
    (a : FeedbackRule n T) (t : Fin T) (p : Fin t.val → Fin (n + 1)) :
    ReachablePrefix q a t p := by
  let k : Counts n T := fun s => if h : s.val < t.val then p ⟨s.val, h⟩ else 0
  refine ⟨k, ?_, transcriptMass_pos_of_weight_pos q hq a k⟩
  funext s
  change (if h : s.val < t.val then p ⟨s.val, h⟩ else 0) = p s
  rw [dite_eq_left s.isLt]

theorem commonPrefixes_iff_all_of_weight_pos (q : MaskLaw T) (hq : ∀ u, 0 < q.weight u)
    (a b : FeedbackRule n T) :
    SameTotalsOnCommonPrefixes q a b ↔ AllPrefixTotalsEqual a b := by
  exact ⟨fun h t p => h t p (reachablePrefix_of_weight_pos q hq a t p)
    (reachablePrefix_of_weight_pos q hq b t p), fun h => h.common q⟩

/-- Neighboring feedback rules agree on every other user's response function. -/
def NeighboringRules (a b : FeedbackRule n T) (i : Fin n) : Prop :=
  ∀ t p j, j ≠ i → a t p j = b t p j

private theorem outputWeight_le_of_one_row (Q : Channel T) (ε : ℝ) (hQ : PureLDP Q ε)
    (x x' y : Matrix n T) (i : Fin n) (h : ∀ j, j ≠ i → x j = x' j) :
    outputWeight Q x y ≤ Real.exp ε * outputWeight Q x' y := by
  classical
  let s : Finset (Fin n) := Finset.univ.erase i
  have htail : (∏ j ∈ s, Q.weight (x j) (y j)) = ∏ j ∈ s, Q.weight (x' j) (y j) := by
    apply Finset.prod_congr rfl
    intro j hj
    rw [h j (Finset.mem_erase.mp hj).1]
  have hpeel (z : Matrix n T) : outputWeight Q z y =
      Q.weight (z i) (y i) * (∏ j ∈ s, Q.weight (z j) (y j)) := by
    unfold outputWeight s
    exact (Finset.mul_prod_erase Finset.univ (fun j : Fin n => Q.weight (z j) (y j))
      (Finset.mem_univ i)).symm
  rw [hpeel x, hpeel x', htail, ← mul_assoc]
  exact mul_le_mul_of_nonneg_right (hQ (x i) (x' i) (y i))
    (Finset.prod_nonneg fun _ _ => Q.nonneg _ _)

theorem transcriptMass_le_of_neighbor (q : MaskLaw T) (ε : ℝ) (hQ : PureLDP q.channel ε)
    (a b : FeedbackRule n T) (i : Fin n) (h : NeighboringRules a b i) (k : Counts n T) :
    transcriptMass q a k ≤ Real.exp ε * transcriptMass q b k := by
  classical
  simp only [transcriptMass_eq_releaseMass_path]
  unfold releaseMass
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro y _
  by_cases hk : counts y = k
  · simp only [hk, ite_true]
    apply outputWeight_le_of_one_row _ _ hQ _ _ _ i
    intro j hj
    exact funext fun t => h t (publicPrefix k t) j hj
  · simp [hk]

theorem transcript_pureDP_of_neighbor (q : MaskLaw T) (ε : ℝ) (hQ : PureLDP q.channel ε)
    (a b : FeedbackRule n T) (i : Fin n) (h : NeighboringRules a b i) (event : Finset (Counts n T)) :
    ∑ k ∈ event, transcriptMass q a k ≤ Real.exp ε * (∑ k ∈ event, transcriptMass q b k) := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun k _ => transcriptMass_le_of_neighbor q ε hQ a b i h k

theorem Dfb_eq_zero_of_D_eq_zero (q : MaskLaw T) (hq : ∀ u, 0 < q.weight u)
    (n : ℕ) (hD : D q.channel n = 0) : Dfb q n = 0 := by
  apply le_antisymm
  · apply csSup_le ⟨0, zero_mem_samePrefixTV q n⟩
    rintro _ ⟨a, b, hc, rfl⟩
    have hab := (commonPrefixes_iff_all_of_weight_pos q hq a b).1 hc
    apply le_of_eq ((TV_eq_zero_iff _ _).2 ?_)
    funext k
    rw [transcriptMass_eq_releaseMass_path, transcriptMass_eq_releaseMass_path]
    exact congrFun ((D_eq_zero_iff _ _).1 hD _ _ (rawOnPath_counts_eq hab k)) k
  · exact le_csSup (samePrefixTV_bddAbove q n) (zero_mem_samePrefixTV q n)

end Paper