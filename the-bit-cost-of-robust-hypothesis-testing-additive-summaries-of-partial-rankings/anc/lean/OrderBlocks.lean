import OrderWalk
import FirstSaving
open scoped Classical BigOperators
open Finset Filter
noncomputable section
namespace Certificate
variable {V E : Type} [Fintype V] [Fintype E]

/-- One oriented coordinate per edge, with neither loops nor duplicate unoriented edges. -/
structure Simple (l r : E → V) : Prop where
  distinct : ∀ e, l e ≠ r e
  unique : ∀ e f, l e = l f → r e = r f → e = f
  directed : ∀ e f, l e = r f → r e ≠ l f

def arc (i j u v : V) (z : ℝ) := if i = u ∧ j = v then z else 0

def skew (l r : E → V) (x : E → ℝ) (i j : V) : ℝ :=
  ∑ e, (arc i j (l e) (r e) (x e) - arc i j (r e) (l e) (x e))

omit [Fintype V] in
theorem skew_diag (l r : E → V) (x : E → ℝ) (i : V) : skew l r x i i = 0 := by
  simp [skew,arc,and_comm]

theorem skew_pair (l r : E → V) (x : E → ℝ) (g : V → V → ℝ) :
    ∑ i, ∑ j, skew l r x i j * g i j =
      ∑ e, x e * (g (l e) (r e) - g (r e) (l e)) := by
  have he (i j : V) (z : ℝ) :
      ∑ u, ∑ v, arc u v i j z * g u v = z * g i j := by
    simp [arc,ite_and,ite_mul]
  unfold skew
  simp only [sum_mul]
  conv_lhs =>
    arg 2
    ext i
    rw [sum_comm]
  rw [sum_comm]
  simp only [sub_mul,sum_sub_distrib,he,mul_sub]

theorem skew_mass (l r : E → V) (x : E → ℝ) (h : Simple l r) :
    2 * mass x ≤ ∑ i, ∑ j, |skew l r x i j| := by
  let s := fun e => if 0 ≤ x e then (1:ℝ) else -1
  let p := fun i j e => l e = i ∧ r e = j
  let a := fun i j => if he : ∃ e, p i j e then s he.choose else 0
  let g := fun i j => a i j - a j i
  have h1 (e) : g (l e) (r e) = s e := by
    have hp : ∃ f, p (l e) (r e) f := ⟨e,rfl,rfl⟩
    have hn : ¬ ∃ f, p (r e) (l e) f := by
      rintro ⟨f,hf,hf'⟩
      exact h.directed f e hf hf'
    simp [g,a,hp,hn,h.unique hp.choose e hp.choose_spec.1 hp.choose_spec.2]
  have h2 (e) : g (r e) (l e) = -s e := by
    rw [← h1]; unfold g;ring
  have h3 (i j) : |g i j| ≤ 1 := by
    by_cases he : ∃ e, p i j e
    · obtain ⟨e,rfl,rfl⟩ := he
      rw [h1]; unfold s;split <;> norm_num
    by_cases hf : ∃ e, p j i e
    · obtain ⟨e,rfl,rfl⟩ := hf
      rw [h2]; unfold s;split <;> norm_num
    simp [g,a,he,hf]
  apply le_trans (b := ∑ i, ∑ j, skew l r x i j * g i j)
  · rw [skew_pair,mass,mul_sum]
    apply sum_le_sum
    intro e _
    rw [h1,h2]
    unfold s
    split
    · next he => rw [abs_of_nonneg he]; linarith
    · next he => rw [abs_of_neg (not_le.mp he)];linarith
  apply sum_le_sum
  intro i _
  apply sum_le_sum
  intro j _
  exact (le_abs_self _).trans (by rw [abs_mul];exact mul_le_of_le_one_right (abs_nonneg _) (h3 i j))


def rowRead (z : V → V → ℝ) (x : Finset V) (i : V) :=
  ∑ j, spin x j * z i j

def reply (z : V → V → ℝ) (x : Finset V) (i : V) : ℝ :=
  if 0 ≤ rowRead z x i then 1 else -1

theorem reply_self (z : V → V → ℝ) (i : V) (h : z i i = 0) :
    (𝔼 x : Finset V, spin x i * reply z x i) = 0 := by
  let s := (univ : Finset V).erase i
  have hi : i ∉ s := notMem_erase _ _
  have he : (univ : Finset (Finset V)) = (insert i s).powerset := by
    simp [s,insert_erase (mem_univ i)]
  rw [expect_eq_sum_div_card,he,sum_powerset_insert hi,← sum_add_distrib,
    sum_eq_zero,zero_div]
  intro x hx
  have hn : i ∉ x := fun h => hi (mem_powerset.mp hx h)
  have hu : rowRead z (insert i x) i = rowRead z x i := by
    apply sum_congr rfl
    intro j _
    by_cases hj : j = i
    · simp [hj,h]
    · simp [spin,hj]
  simp [reply,hu,spin,hn]
  split <;> norm_num

def block (x y : ℝ) : ℝ := if y = 1 then (if x = 1 then 1 else 0)
  else (if x = 1 then 2 else 3)

def signed (x : ℝ) := x = 1 ∨ x = -1

theorem block_identity {x y u v : ℝ} (hx : signed x) (hy : signed y)
    (hu : signed u) (hv : signed v) :
    (if block x y < block u v then (1:ℝ) else if block u v < block x y then -1 else 0)
      = (y - v)/2 + (y + v)*(u - x)/4 := by
  rcases hx with rfl|rfl <;> rcases hy with rfl|rfl <;>
    rcases hu with rfl|rfl <;> rcases hv with rfl|rfl <;> norm_num [block]

def orient (a b : V → ℝ) (i j : V) : ℝ :=
  if a i = a j then cmp b i j else cmp a i j

theorem refine_order (a b : V → ℝ) (hb : Function.Injective b) :
    ∃ f : V → ℝ, Function.Injective f ∧ ∀ i j, cmp f i j = orient a b i j := by
  let p (i : V) := ({t ∈ univ | a t < a i ∨ a t = a i ∧ b t < b i} : Finset V)
  let f := fun i => ((p i).card:ℝ)
  have lt (i j : V) (h : a i < a j ∨ a i = a j ∧ b i < b j) : f i < f j := by
    apply Nat.cast_lt.mpr
    apply card_lt_card
    constructor
    · intro k hk
      simp only [p,mem_filter,mem_univ,true_and] at hk ⊢
      rcases hk with hk|⟨hk,hk'⟩ <;> rcases h with h|⟨h,h'⟩
      · exact Or.inl (hk.trans h)
      · exact Or.inl (hk.trans_eq h)
      · exact Or.inl (hk.trans_lt h)
      · exact Or.inr ⟨hk.trans h,hk'.trans h'⟩
    · intro hsub
      have hi : i ∈ p j := mem_filter.mpr ⟨mem_univ _,h⟩
      have := hsub hi
      simp [p] at this
  refine ⟨f,?_,?_⟩
  · intro i j he
    by_contra h
    rcases lt_trichotomy (a i) (a j) with h1|h1|h1
    · exact (lt i j (Or.inl h1)).ne he
    · rcases lt_or_gt_of_ne (hb.ne h) with h2|h2
      · exact (lt i j (Or.inr ⟨h1,h2⟩)).ne he
      · exact (lt j i (Or.inr ⟨h1.symm,h2⟩)).ne he.symm
    · exact (lt j i (Or.inl h1)).ne he.symm
  intro i j
  rcases lt_trichotomy (a i) (a j) with h|h|h
  · simp [orient,h,h.ne,cmp,lt i j (.inl h)]
  · rcases lt_trichotomy (b i) (b j) with h'|h'|h'
    · simp [orient,h,cmp,h',lt i j (.inr ⟨h,h'⟩)]
    · simp [orient,cmp,hb h']
    · have hl := lt j i (.inr ⟨h.symm,h'⟩)
      simp [orient,h,cmp,h',hl,hl.not_gt,h'.not_gt]
  · have hl := lt j i (.inl h)
    simp [orient,h.ne',cmp,h,hl,hl.not_gt,h.not_gt]


omit [Fintype V] in
theorem opposite_tie (a b : V → ℝ) (i j : V) :
    orient a b i j + orient a (-b) i j = 2 * cmp a i j := by
  by_cases h : a i = a j
  · simp only [orient,h,ite_true,cmp,Pi.neg_apply,neg_lt_neg_iff]
    split_ifs <;> linarith
  · rw [orient,orient,ite_eq_right h,ite_eq_right h,two_mul]

def scoreSum (x : E → ℝ) (l r : E → V) (a : V → ℝ) :=
  ∑ e, x e * cmp a (l e) (r e)

theorem break_ties (x : E → ℝ) (l r : E → V) (a : V → ℝ) :
    ∃ f : V → ℝ, Function.Injective f ∧ scoreSum x l r a ≤ scoreSum x l r f := by
  let b : V → ℝ := fun i => ((Fintype.equivFin V i).val:ℝ)
  have hb : Function.Injective b := fun _ _ h => (Fintype.equivFin V).injective
    (Fin.ext (Nat.cast_injective h))
  obtain ⟨f,hf,hf'⟩ := refine_order a b hb
  obtain ⟨g,hg,hg'⟩ := refine_order a (-b) (fun _ _ h => hb (neg_injective h))
  have he : scoreSum x l r f + scoreSum x l r g = 2 * scoreSum x l r a := by
    unfold scoreSum
    rw [← sum_add_distrib,mul_sum]
    apply sum_congr rfl
    intro e _
    rw [← mul_add,hf',hg',opposite_tie];ring
  rcases le_total (scoreSum x l r f) (scoreSum x l r g) with h|h
  · exact ⟨g,hg,by linarith⟩
  · exact ⟨f,hf,by linarith⟩


def byBlock (a b : V → ℝ) := fun i => block (a i) (b i)

def potential (x : E → ℝ) (l r : E → V) (p : V → ℝ) :=
  ∑ e, x e * (p (l e) - p (r e))

theorem two_blocks (l r : E → V) (x : E → ℝ) (a b : V → ℝ)
    (ha : ∀ i, signed (a i)) (hb : ∀ i, signed (b i)) :
    2 * (scoreSum x l r (byBlock a b) + scoreSum x l r (byBlock (-a) (-b))) =
      (∑ i, b i * ∑ j, a j * skew l r x i j) - potential x l r (fun i => a i*b i) := by
  have hh : (∑ i, b i * ∑ j, a j * skew l r x i j) =
      ∑ i, ∑ j, skew l r x i j * (b i * a j) := by
    simp only [mul_sum]; apply sum_congr rfl;intro i _
    apply sum_congr rfl;intros;ring
  have hn {z : ℝ} (h : signed z) : signed (-z) := by rcases h with rfl|rfl <;> simp [signed]
  rw [hh,skew_pair]
  unfold scoreSum potential
  rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro e _
  have h1 : cmp (byBlock a b) (l e) (r e) =
      (b (l e) - b (r e))/2 + (b (l e) + b (r e))*(a (r e) - a (l e))/4 :=
    block_identity (ha _) (hb _) (ha _) (hb _)
  have h2 : cmp (byBlock (-a) (-b)) (l e) (r e) =
      (-b (l e) - -b (r e))/2 + (-b (l e) + -b (r e))*(-a (r e) - -a (l e))/4 :=
    block_identity (hn (ha _)) (hn (hb _)) (hn (ha _)) (hn (hb _))
  rw [h1,h2]
  ring

theorem weighted_half (l r : E → V) (x : E → ℝ) (hs : Simple l r) :
    ∃ f : V → ℝ, Function.Injective f ∧
      Real.sqrt (2/Real.pi) / 2 * mass x ≤ Real.sqrt (Fintype.card V) * scoreSum x l r f := by
  let z := skew l r x
  let f := fun t : Finset V => byBlock (spin t) (reply z t)
  let g := fun t : Finset V => byBlock (-(spin t)) (-(reply z t))
  have hex (t : Finset V) :
      2 * (scoreSum x l r (f t) + scoreSum x l r (g t)) =
      (∑ i, |rowRead z t i|) - potential x l r (fun i => spin t i * reply z t i) := by
    unfold f g
    rw [two_blocks _ _ _ _ _ (fun i => by unfold signed spin;split <;> simp)
      (fun i => by unfold signed reply;split <;> simp)]
    congr 1
    apply sum_congr rfl
    intro i _
    change reply z t i * rowRead z t i = _
    unfold reply
    split
    · next h => simp [abs_of_nonneg h]
    · next h => simp [abs_of_neg (not_le.mp h)]
  have h0 (i : V) := reply_self z i (skew_diag l r x i)
  have hg : (𝔼 t, potential x l r (fun i => spin t i * reply z t i)) = 0 := by
    unfold potential
    rw [expect_sum_comm]
    apply sum_eq_zero
    intro e _
    rw [← mul_expect,expect_sub_distrib,h0,h0,sub_zero,mul_zero]
  let F (t : Finset V) := scoreSum x l r (f t) + scoreSum x l r (g t)
  have hE : 2 * (𝔼 t, F t) = ∑ i, 𝔼 t, |rowRead z t i| := by
    unfold F
    rw [mul_expect]
    simp_rw [hex]
    rw [expect_sub_distrib,hg,sub_zero,expect_sum_comm]
  have hh := sum_le_sum (s := univ) (fun i _ => row_bound (z i) i (skew_diag l r x i))
  rw [← mul_sum,← mul_sum] at hh
  have he : Real.sqrt (2/Real.pi) * (2*mass x) ≤
      Real.sqrt (Fintype.card V) * (2 * (𝔼 t, F t)) := by
    rw [hE]; exact (mul_le_mul_of_nonneg_left (skew_mass l r x hs) (Real.sqrt_nonneg _)).trans hh
  obtain ⟨t,_,ht⟩ := exists_max_image univ F univ_nonempty
  have ht' : (𝔼 t, F t) ≤ F t := (expect_le_expect ht).trans_eq (Fintype.expect_const _)
  have hu := mul_le_mul_of_nonneg_left ht' (Real.sqrt_nonneg (Fintype.card V))
  unfold F at hu
  rcases le_total (scoreSum x l r (f t)) (scoreSum x l r (g t)) with h|h
  · obtain ⟨a,ha,ha'⟩ := break_ties x l r (g t)
    refine ⟨a,ha,?_⟩
    unfold F at he
    nlinarith only [hu,he,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (Fintype.card V)),
      mul_le_mul_of_nonneg_left ha' (Real.sqrt_nonneg (Fintype.card V))]
  · obtain ⟨a,ha,ha'⟩ := break_ties x l r (f t)
    refine ⟨a,ha,?_⟩
    unfold F at he
    nlinarith only [hu,he,mul_le_mul_of_nonneg_left h (Real.sqrt_nonneg (Fintype.card V)),
      mul_le_mul_of_nonneg_left ha' (Real.sqrt_nonneg (Fintype.card V))]

#print axioms weighted_half
end Certificate