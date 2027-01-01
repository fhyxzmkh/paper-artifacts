import Draw
open Finset
noncomputable section
namespace Roster.Draw
open Scan

variable {n w T m r : ℕ} {S : Type} [Fintype S] {P : Finset (Fin w)}
abbrev Stage (n : ℕ) := Fin ((2^n)^3)

/-- The public paths are all tables output by the generator, without retaining
    the argument that produced them. Finiteness follows from the alphabet. -/
def Tables (c : Clock n S) (R : Rule P 1 c.layer (tree n)) :=
  {y : S → Finset (Fin w) // ∃ x, (R.run x).set = y}

instance (c : Clock n S) (R : Rule P 1 c.layer (tree n)) : Fintype (Tables c R) := by
  classical
  unfold Tables
  exact Fintype.ofFinite _

structure Code (c : Clock n S) (R : Rule P 1 c.layer (tree n)) (T m r : ℕ) where
  index : S ≃ Stage n
  paths : Tables c R ≃ Fin r
  hw : 0 < w
  fits : (2^n)^3 * ((m+1)*w) ≤ T

namespace Code
variable {c : Clock n S} {R : Rule P 1 c.layer (tree n)} (b : Code c R T m r)
def path (x : S → ℝ) : Fin r := b.paths ⟨(R.run x).set,x,rfl⟩

def atTime (i : Stage n) :=
  T - (2^n)^3 * ((m+1)*w) + c.rank (b.index.symm i) * ((m+1)*w)

theorem within (i : Stage n) : b.atTime i + (m+1)*w ≤ T := by
  have h := Nat.mul_le_mul_right ((m+1)*w) (c.fits (b.index.symm i))
  rw [Nat.succ_mul] at h
  unfold atTime
  have ht := b.fits
  omega

theorem apart_of_rank {i j : Stage n} (h : c.rank (b.index.symm i) < c.rank (b.index.symm j)) :
    b.atTime i + (m+1)*w ≤ b.atTime j := by
  have e := Nat.mul_le_mul_right ((m+1)*w) h
  rw [Nat.succ_mul] at e
  unfold atTime
  omega

def family : Family (Fin r) (Stage n) T m w where
  L t := {
    start := b.atTime
    fits := b.within
    labels := fun i => (b.paths.symm t).val (b.index.symm i)
    active := by
      intro i
      obtain ⟨x,h⟩ := (b.paths.symm t).property
      rw [← h]
      exact (R.run x).active _
    apart := by
      intro i j ne
      have h : c.rank (b.index.symm i) ≠ c.rank (b.index.symm j) :=
        fun eq => ne (b.index.symm.injective (c.inj eq))
      rcases lt_or_gt_of_ne h with lt | gt
      · exact Or.inl (b.apart_of_rank lt)
      · exact Or.inr (b.apart_of_rank gt)
  }
  clock := by intros; rfl

theorem labels (x : S → ℝ) (i : Stage n) :
    (b.family.L (b.path x)).labels i = (R.run x).set (b.index.symm i) := by
  exact congrArg (fun z : Tables c R => z.val (b.index.symm i))
    (b.paths.symm_apply_apply ⟨(R.run x).set,x,rfl⟩)

theorem onto (p : Fin r) : ∃ x, b.path x = p := by
  obtain ⟨x,h⟩ := (b.paths.symm p).property
  exact ⟨x, b.paths.eq_symm_apply.mp (Subtype.ext h)⟩

theorem causal {x y : S → ℝ} (i : S)
    (eq : ∀ j, c.layer j < c.layer i → x j = y j) :
    b.family.same (b.path x) (b.path y) (b.index i) := by
  intro k hk
  change b.atTime k ≤ b.atTime (b.index i) at hk
  have h : c.layer (b.index.symm k) ≤ c.layer i := by
    by_contra! lt
    have h' := c.ordered _ _ lt
    have a := b.apart_of_rank (i := b.index i) (j := k) (by simpa using h')
    have hw := b.hw
    have hp : 0 < (m+1)*w := by positivity
    omega
  rw [b.labels,b.labels]
  exact R.delay _ _ _ (fun t ht => eq t (ht.trans_le h))

theorem visits (x : S → ℝ) (u : Fin w) (z : Stage n → ℝ) :
    ∑ j ∈ (b.family.L (b.path x)).visits u, z j =
    load (R.run x).set (fun i => z (b.index i)) u := by
  unfold Scan.Layout.visits load
  rw [sum_filter,← Equiv.sum_comp b.index]
  exact sum_congr rfl fun i _ => by simp [b.labels]

/-- On a fixed point of the strictly delayed update, the realized allocations
    coincide with the inputs to the tree at every stage. -/
theorem choose_path (e : Fin r → Stage n → ℝ) (ad : b.family.Admissible e) :
    ∃ x, ∀ i, e (b.path x) (b.index i) = x i := by
  let f := fun (x : S → ℝ) (i : S) => e (b.path x) (b.index i)
  have d (x y : S → ℝ) (i : S)
      (h : ∀ j, c.layer j < c.layer i → x j = y j) : f x i = f y i :=
    ad.2.2 _ _ _ (b.causal i h)
  obtain ⟨x,hx⟩ := feedback c f d
  exact ⟨x,fun i => congrFun hx i⟩

theorem hard : b.family.Hard n := by
  intro e ad
  obtain ⟨x,hx⟩ := b.choose_path e ad
  have eq : (fun i => e (b.path x) (b.index i)) = x := funext hx
  have a := (R.run x).read
  refine ⟨b.path x, (R.run x).chosen, (a.valid 1).mp ?_,(R.run x).greedy,?_⟩
  · constructor
    · intro i
      rw [← hx i]
      exact ad.1 _ _
    · intro u _
      have h := ad.2.1 (b.path x) u
      rw [b.visits,eq] at h
      exact h
  · rw [← Equiv.sum_comp b.index]
    simp_rw [hx]
    exact a.cost.ge

theorem cap (p : Fin r) (o : Fin w) :
    ((b.family.L p).visits o).card ≤ 2^n := by
  obtain ⟨x,rfl⟩ := b.onto p
  let ix := fun (i : Stage n) => c.layer (b.index.symm i)
  have h : Set.InjOn ix ((b.family.L (b.path x)).visits o : Set (Stage n)) := by
    intro i hi j hj eq
    have a := (mem_filter.mp hi).2
    have d := (mem_filter.mp hj).2
    rw [b.labels] at a d
    exact b.index.symm.injective ((R.run x).per a d eq)
  rw [← card_image_of_injOn h]
  exact le_trans (card_le_card (show _ ⊆ range (2^n) by
    intro i hi
    obtain ⟨j,_,rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (c.bounded _))) (card_range _).le

theorem offline (p : Fin r) (g : Play n) (hg : g.feasible 1) :
    ∃ e : Stage n → ℝ, (∀ a, 0 < e a) ∧
      (∀ o, ∑ a ∈ (b.family.L p).visits o, e a ≤ 1) ∧ fee e = g.cost := by
  obtain ⟨x,rfl⟩ := b.onto p
  obtain ⟨y,hy⟩ := (R.run x).write g
  have ok := (hy.valid 1).mpr hg
  let z := fun a => y (b.index.symm a)
  refine ⟨z,fun i => ok.1 _,?_,?_⟩
  · intro u
    rw [b.visits]
    have eq : (fun i => z (b.index i)) = y := by funext i; simp [z]
    rw [eq]
    by_cases hu : u ∈ P
    · exact ok.2 _ hu
    · rw [absent (R.run x).within _ hu]
      norm_num
  · unfold fee
    rw [← Equiv.sum_comp b.index]
    simp only [z,Equiv.symm_apply_apply]
    exact hy.cost
end Code

abbrev Bundle (n T m w r : ℕ) := Family (Fin r) (Stage n) T m w

/-- Every path has a common grid of consecutive layers and at most
    one active stage per slot in each layer. All slack precedes stage 0. -/
def Layered (F : Bundle n T m w r) : Prop :=
  0 < r ∧ (2^n)^3 * ((m+1)*w) ≤ T ∧
  (∀ x i, (F.L x).start i =
    T - (2^n)^3 * ((m+1)*w) + i.val * ((m+1)*w)) ∧
  (∀ x o, ((F.L x).visits o).card ≤ 2^n) ∧
  (∀ x o i j, o ∈ (F.L x).labels i → o ∈ (F.L x).labels j →
    i.val / (2^n)^2 = j.val / (2^n)^2 → i = j)

def Alloc (F : Bundle n T m w r) (p : Fin r) (z : Stage n → ℝ) : Prop :=
  (∀ i, 0 < z i) ∧ ∀ o, ∑ i ∈ (F.L p).visits o, z i ≤ 1

def Writes (F : Bundle n T m w r) : Prop :=
  ∀ p, ∀ g : Play n, g.feasible 1 → ∃ z, Alloc F p z ∧ fee z = g.cost

theorem index_exists (c : Clock n S) :
    ∃ f : S ≃ Stage n, ∀ i, (f i).val = c.rank i := by
  let f := fun i => (⟨c.rank i, c.fits i⟩ : Stage n)
  have inj : Function.Injective f := fun _ _ h => c.inj (congrArg Fin.val h)
  have bij := (Fintype.bijective_iff_injective_and_card f).mpr
    ⟨inj, by simp [c.count]⟩
  exact ⟨Equiv.ofBijective f bij,fun _ => rfl⟩

theorem regular {c : Clock n S} {R : Rule P 1 c.layer (tree n)} (b : Code c R T m r)
    (grid : Grid c) (rank : ∀ i, (b.index i).val = c.rank i) :
    Layered b.family := by
  have val (i : Stage n) : c.rank (b.index.symm i) = i.val := by
    rw [← rank,Equiv.apply_symm_apply]
  have lv (i : Stage n) : i.val / (2^n)^2 = c.layer (b.index.symm i) := by
    have d := grid (b.index.symm i)
    rw [val] at d
    have hn : 0 < (2^n)^2 := by positivity
    apply Nat.le_antisymm
    · apply Nat.le_of_lt_succ
      rw [Nat.div_lt_iff_lt_mul hn, Nat.succ_mul]
      exact d.2
    · exact (Nat.le_div_iff_mul_le hn).mpr d.1
  refine ⟨Nat.zero_lt_of_lt (b.path (fun _ => 0)).isLt, b.fits,?_,b.cap,?_⟩
  · intro x i
    change b.atTime i = _
    unfold Code.atTime
    rw [val]
  · intro x o i j hi hj e
    obtain ⟨z,rfl⟩ := b.onto x
    rw [b.labels] at hi hj
    rw [lv,lv] at e
    exact b.index.symm.injective ((R.run z).per hi hj e)

/-- The family is fixed before a policy is given. The existential path
    inside Hard may depend on the policy. -/
theorem realize (n T m w : ℕ) (hw : size n ≤ w)
    (fits : (2^n)^3 * ((m+1)*w) ≤ T) :
    ∃ (r : ℕ) (F : Bundle n T m w r), Layered F ∧ Writes F ∧ F.Hard n := by
  classical
  obtain ⟨S,inst,c,grid,⟨supply⟩⟩ := build (Fin w) n
  obtain ⟨P,_,hp⟩ := Finset.exists_subset_card_eq
    (s := (univ : Finset (Fin w))) (n := size n) (by simpa)
  let R := supply P 1 (by decide) (by simpa using hp)
  obtain ⟨idx,rank⟩ := index_exists c
  let r := Fintype.card (Tables c R)
  let b : Code c R T m r := ⟨idx,Fintype.equivFin _,lt_of_lt_of_le
    (by unfold size; positivity) hw,fits⟩
  refine ⟨r,b.family, regular b grid rank,?_,b.hard⟩
  intro p g hg
  obtain ⟨y,hy,by',cy⟩ := b.offline p g hg
  exact ⟨y,⟨hy,by'⟩,cy⟩

theorem offline_alloc {F : Bundle n T m w r} (h : Writes F) (p : Fin r) :
    ∃ z, Alloc F p z ∧ fee z ≤ 5*((2:ℝ)^n)^3 := by
  obtain ⟨⟨g,hg,cg⟩,_⟩ := Play.separation n
  obtain ⟨z,hz,cz⟩ := h p g hg
  exact ⟨z,hz,cz.trans_le cg⟩

#print axioms Code.choose_path
#print axioms Code.hard
#print axioms Code.offline
#print axioms realize
#print axioms offline_alloc
end Roster.Draw
