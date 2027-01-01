import WidthThreshold
import WeightedOrders
open Finset Filter
open scoped Classical BigOperators
noncomputable section
namespace Certificate
namespace Wd
variable {I K : Type} [Fintype I] {k d : ℕ}

abbrev Pair (k : ℕ) := Pairs (Fin k)
def left (e : Pair k) := e.val.1
def right (e : Pair k) := e.val.2

theorem pair_card (k : ℕ) : Fintype.card (Pair k) = k.choose 2 := by
  let f (i j : Fin k) : ℕ := if i < j then 1 else 0
  have h : (∑ i, ∑ j, f i j) = Fintype.card (Pair k) := by
    unfold Pair Pairs
    rw [Fintype.card_subtype]
    rw [← Fintype.sum_prod_type' f]
    unfold f
    rw [← sum_filter]; simp
  have he (i j : Fin k) : f i j + f j i = 1 - if i=j then (1:ℕ) else 0 := by
    rcases lt_trichotomy i j with h|h|h
    · simp [f,h,h.not_gt,h.ne]
    · simp [f,h]
    · simp [f,h,h.not_gt,h.ne']
  have hh : 2*Fintype.card (Pair k) = k*(k-1) := by
    rw [← h,two_mul]
    conv_lhs => rhs;rw [sum_comm]
    rw [← sum_add_distrib]
    apply Eq.trans _ (show (∑ _ : Fin k, (k-1)) = k*(k-1) by simp)
    apply sum_congr rfl;intro i _
    rw [← sum_add_distrib]
    simp_rw [he]
    rw [sum_tsub_distrib _ (f := fun _ => 1) (g := fun j => if i=j then 1 else 0) (by intro j _;split <;> simp)]
    simp
  rw [Nat.choose_two_right,← hh,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]

theorem pair_star (hk : 0 < k) :
    ∃ root : Fin k, ∀ v, v ≠ root → ∃ e : Pair k, left e = v ∧ right e = root := by
  let root : Fin k := ⟨k-1,by omega⟩
  refine ⟨root,fun v h => ⟨⟨(v,root),?_⟩,rfl,rfl⟩⟩
  change v < root
  have hn : v.val ≠ k-1 := fun e => h (Fin.ext e)
  change v.val < k-1
  omega


/-- A report fixes the d displayed positions. The remaining labels
can be ordered arbitrarily within the constant tail of the score list. -/
def laws (σ : I → Perm k) (p : Fin k → ℝ) (j : Fin k) (i : I) := p (σ i j)

def level (p : Fin k → ℝ) (t u : Fin k) : ℚ :=
  if p u < p t then 1 else if p t < p u then -1 else 0

theorem level_neg (p : Fin k → ℝ) (t u : Fin k) : level p u t = -level p t u := by
  rcases lt_trichotomy (p t) (p u) with h|h|h
  · simp [level,h,h.not_gt]
  · simp [level,h]
  · simp [level,h,h.not_gt]

def swing (p : Fin k → ℝ) (t : Fin k) := ∑ u, level p t u

def baseline (σ : I → Perm k) (p : Fin k → ℝ) (e : Pair k) (i : I) :=
  level p (σ i (left e)) (σ i (right e))

def balanced (p : Fin k → ℝ) (t u : Fin k) :=
  level p t u - (swing p t - swing p u) / k

def residual (σ : I → Perm k) (p : Fin k → ℝ) (e : Pair k) (i : I) :=
  balanced p (σ i (left e)) (σ i (right e))

theorem balanced_zero (hk : 0 < k) (p : Fin k → ℝ) (t : Fin k) :
    ∑ u, balanced p t u = 0 := by
  have h : ∑ u, swing p u = 0 := by
    have he : ∑ i, ∑ j, level p i j = -∑ i, ∑ j, level p i j := by
      conv_rhs => rw [sum_comm]
      simp only [← sum_neg_distrib]
      exact sum_congr rfl fun i _ => sum_congr rfl fun j _ => level_neg _ j i
    unfold swing
    linarith
  unfold balanced
  rw [sum_sub_distrib,← sum_div,sum_sub_distrib,h,sum_const,card_fin,nsmul_eq_mul,sub_zero,
    mul_div_cancel_left₀ _ (by positivity)]
  exact sub_self _

omit [Fintype I] in
theorem residual_zero (hk : 0 < k) (σ : I → Perm k) (p : Fin k → ℝ) (i : I) (root : Fin k) :
    col (residual σ p) i ∈ (incidence left right root).ker := by
  apply LinearMap.mem_ker.mpr
  ext v
  let w := fun j u => (balanced p (σ i j) (σ i u):ℝ)
  have hz (j) : w j j = 0 := by simp [w,balanced,level]
  have ha (j u) : w u j = -w j u := by
    unfold w balanced
    rw [level_neg p (σ i j) (σ i u)]
    push_cast;ring
  have h (j) : ∑ u, w j u = 0 := by
    have hh := Equiv.sum_comp (σ i) (balanced p (σ i j))
    rw [balanced_zero hk] at hh
    unfold w;exact_mod_cast hh
  have he := full_edges (simple_pairs k) (pair_card k)
    (fun j u => if j = v.val then w j u else 0) (fun j => by simp [hz])
  have hl : (∑ j, ∑ u, if j = v.val then w j u else 0) = 0 := by
    apply sum_eq_zero;intro j _
    by_cases hj : j = v.val <;> simp [hj,h]
  rw [hl] at he
  simp only [incidence,LinearMap.pi_apply,pair_eq,Pi.zero_apply]
  refine Eq.trans ?_ he.symm
  apply sum_congr rfl;intro e _
  rw [ha e.val.1 e.val.2]
  by_cases h1 : e.val.1 = v.val <;> by_cases h2 : e.val.2 = v.val <;>
    simp [col,residual,left,right,w,h1,h2]


variable {S : Type} [Fintype S]

/-- A total-count row and rank counts within each group. The two tables
of the paper use a constant group and the displayed set, respectively. -/
def countsBy (σ : I → Perm k) (d : ℕ) (group : I → S) :
    Option (S × Fin k × Fin k) → I → ℚ
  | none, _ => 1
  | some (g,j,t), i => if group i = g ∧ σ i j = t ∧ t.val < d then 1 else 0

def tailConst (p : Fin k → ℝ) (d : ℕ) (u : ℝ) :=
  ∀ t : Fin k, d ≤ t.val → p t = u

theorem fixed_scores (σ : I → Perm k) (group : I → S) {v : Vec I}
    (h : table (countsBy σ d group) v = 0)
    (j : Fin k) (f : Fin k → ℝ) (a : ℝ) (h0 : ∀ t : Fin k, d ≤ t.val → f t = a) :
    ∑ i, f (σ i j)*v i = 0 := by
  have ht := congrFun h none
  simp [table_apply,countsBy] at ht
  have hw (t : Fin k) (hd : t.val < d) : ∑ i, (if σ i j=t then v i else 0) = 0 := by
    have he (g : S) : ∑ i, (if group i=g then (if σ i j=t then v i else 0) else 0) = 0 := by
      have hh := congrFun h (some (g,j,t))
      rw [table_apply,Pi.zero_apply] at hh
      apply Eq.trans _ hh
      apply sum_congr rfl
      intro i _
      by_cases hg : group i = g <;> by_cases hi : σ i j = t <;> simp [countsBy,hd,hi,hg]
    have hh := sum_eq_zero (s := univ) (fun g _ => he g)
    rw [sum_comm] at hh
    simpa using hh
  have he (t : Fin k) : ∑ i, ((f t-a) * (if σ i j=t then v i else 0)) = 0 := by
    rw [← mul_sum]
    by_cases hd : t.val < d
    · rw [hw t hd,mul_zero]
    · rw [h0 t (le_of_not_gt hd),sub_self,zero_mul]
  have hs := sum_eq_zero (s := univ) (fun t _ => he t)
  rw [sum_comm] at hs
  calc
    _ = (∑ i, ∑ t, ((f t-a) * (if σ i j=t then v i else 0))) + a * ∑ i, v i := by
      rw [mul_sum,← sum_add_distrib]
      apply sum_congr rfl
      intro i _
      simp only [mul_ite,mul_zero,sum_ite_eq,mem_univ,ite_true]
      ring
    _ = 0 := by rw [hs,ht,mul_zero,zero_add]

theorem residual_free (σ : I → Perm k) (group : I → S) {p : Fin k → ℝ} {u : ℝ}
    (hp : tailConst p d u) (v : Vec I) (hv : table (countsBy σ d group) v = 0) :
    table (baseline σ p) v = table (residual σ p) v := by
  let A := ∑ a : Fin k, (if p a < u then (1:ℚ) else if u < p a then -1 else 0)
  have hs (j) : ∑ i, (swing p (σ i j):ℝ)*v i = 0 := by
    apply fixed_scores σ group hv j (fun t => (swing p t:ℝ)) A
    intro t ht
    simp only [swing,level,hp t ht,A]
  ext e
  rw [table_apply,table_apply]
  apply Eq.symm
  calc
    _ = (∑ i, (baseline σ p e i:ℝ)*v i) -
        ((∑ i, (swing p (σ i (left e)):ℝ)*v i) -
        ∑ i, (swing p (σ i (right e)):ℝ)*v i) / k := by
      rw [← sum_sub_distrib, sum_div, ← sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      unfold baseline residual balanced
      push_cast
      ring
    _ = _ := by rw [hs,hs,sub_self,zero_div,sub_zero]


theorem canonical (σ : I → Perm k) (p : Fin k → ℝ) :
    noTieBias (differences (laws σ p)) (table (baseline σ p)) := by
  have hx (e : Pair k) (i : I) :
      table (baseline σ p) (Pi.single i 1) e = (baseline σ p e i:ℝ) := by rw [table_col];rfl
  have he (e : Pair k) (i : I) :
      differences (laws σ p) e i = p (σ i (left e)) - p (σ i (right e)) := rfl
  constructor
  · intro e i
    change |table (baseline σ p) (Pi.single i 1) e| ≤ 1 ∧
      differences (laws σ p) e i * table (baseline σ p) (Pi.single i 1) e =
        |differences (laws σ p) e i|
    rw [hx,he]
    rcases lt_trichotomy (p (σ i (left e))) (p (σ i (right e))) with h|h|h
    · simp [baseline,level,h,h.not_gt,abs_of_neg (sub_neg.mpr h)]
    · simp [baseline,level,h]
    · simp [baseline,level,h,abs_of_pos (sub_pos.mpr h)]
  · intro e i hi
    rw [he,sub_eq_zero] at hi
    simp [hx,baseline,level,hi]

def problem (σ : I → Perm k) (group : I → S) {p : Fin k → ℝ} {u : ℝ}
    (hp : tailConst p d u) (root : Fin k)
    (hd : ∀ e, 0 < mass (differences (laws σ p) e)) :
    Instance I (Pair k) (Option (S × Fin k × Fin k)) where
  M := countsBy σ d group
  y := differences (laws σ p)
  H := baseline σ p
  R := residual σ p
  W := (incidence left right root).ker
  nonzero := hd
  baseline := canonical σ p
  residual := residual_free σ group hp
  cyclic := fun i => residual_zero root.pos σ p i root


theorem model_conditions (σ : I → Perm k) (group : I → S) {p : Fin k → ℝ} {u : ℝ}
    (hp : tailConst p d u) (root : Fin k)
    (hd : ∀ e, 0 < mass (differences (laws σ p) e)) :
    Ranked (problem σ group hp root hd) left right ∧
    Missing (problem σ group hp root hd) left right (k-d) := by
  constructor
  · intro i
    refine ⟨fun j => -p (σ i j),fun j => -((swing p (σ i j)):ℝ) / k,?_⟩
    intro e
    change ((balanced p (σ i (left e)) (σ i (right e))):ℝ) = _
    unfold balanced
    have he (j t) : ((level p (σ i j) (σ i t)):ℝ) = cmp (fun j => -p (σ i j)) j t := by
      simp only [level,cmp,neg_lt_neg_iff]
      split_ifs <;> norm_num
    push_cast
    rw [he];ring
  · intro i
    let T := univ.filter (fun j => d ≤ (σ i j).val)
    refine ⟨T,?_,?_⟩
    · have hh : T.card = (univ.filter (fun j : Fin k => d ≤ j.val)).card := by
        unfold T
        rw [card_filter,card_filter]
        exact Equiv.sum_comp (σ i) (fun j => if d ≤ j.val then (1:ℕ) else 0)
      rw [hh]
      rcases lt_or_ge d k with h|h
      · rw [show (univ.filter (fun j : Fin k => d ≤ j.val)) = Ici (⟨d,h⟩ : Fin k) by
          ext j; simp [Fin.le_def],Fin.card_Ici]
      · have hx : ∀ j : Fin k, ¬ d ≤ j.val := fun j => by omega
        simp [hx,Nat.sub_eq_zero_of_le h]
    · intro e he ht
      change p (σ i (left e)) - p (σ i (right e)) = 0
      rw [hp _ (mem_filter.mp he).2,hp _ (mem_filter.mp ht).2,sub_self]

theorem partial_upper {a : ℝ} (ha : 0 < a) (ha' : a^4 > 2*Real.pi) :
    ∀ᶠ k : ℕ in atTop, ∀ {I S : Type} [Fintype I] [Nonempty I] [Fintype S]
      {d : ℕ} (σ : I → Perm k) (group : I → S) (p : Fin k → ℝ) (u : ℝ),
      d ≤ k → a * boundary k ≤ (k:ℝ)-d → tailConst p d u →
      (∀ e, 0 < mass (differences (laws σ p) e)) →
      rankCost (countsBy σ d group) (differences (laws σ p)) ≤
        rationalRank (countsBy σ d group) (differences (laws σ p)) ∧
      rationalRank (countsBy σ d group) (differences (laws σ p)) < (k-1).choose 2 := by
  filter_upwards [upper_rank_from_rankings ha ha',eventually_gt_atTop (0:ℕ)] with k h hk
  intro I S _ _ _ d σ group p u hdk hs hp hd
  obtain ⟨root,hstar⟩ := pair_star hk
  let D := problem σ group hp root hd
  let G : GraphModel D left right := ⟨root,hstar,by rw [Fintype.card_fin]; exact pair_card k,rfl⟩
  obtain ⟨hr,hm⟩ := model_conditions σ group hp root hd
  exact h hdk hs G (simple_pairs k) hr hm

#print axioms partial_upper

end Wd
end Certificate