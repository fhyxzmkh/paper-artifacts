import Gaussian
open Finset
noncomputable section
namespace Roster.Draw
abbrev Four := Fin 4
variable {n w : ℕ} {U S : Type}

/-- The clock ranks the stages inside the stream. Four copies interleave
    on every layer, followed by a second half on the same clock. -/
structure Clock (n : ℕ) (S : Type) [Fintype S] where
  layer : S → ℕ
  rank : S → ℕ
  bounded : ∀ a, layer a < 2^n
  fits : ∀ a, rank a < (2^n)^3
  inj : Function.Injective rank
  ordered : ∀ i j, layer i < layer j → rank i < rank j
  count : Fintype.card S = (2^n)^3

abbrev Half (S : Type) := Four × S
abbrev Next (S : Type) := Bool × Half S
def size (n : ℕ) := (16:ℕ)^(2^n-1)
theorem size_step (n : ℕ) : size (n+1) = 16*(size n)^2 := (Horizon.labels n).symm

def base : Clock 0 Unit where
  layer _ := 0
  rank _ := 0
  bounded := by simp
  fits := by simp
  inj := by intro i j _; exact Subsingleton.elim _ _
  ordered := by simp
  count := by simp

variable [Fintype S]
def nextClock (c : Clock n S) : Clock (n+1) (Next S) where
  layer a := (if a.1 then 2^n else 0) + c.layer a.2.2
  rank a := (if a.1 then 4*(2^n)^3 else 0) + 4*c.rank a.2.2 + a.2.1.val
  bounded := by
    rintro ⟨b,i,s⟩
    have h := c.bounded s
    rw [pow_succ]
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  fits := by
    rintro ⟨b,i,s⟩
    have h := c.fits s
    rw [pow_succ 2 n,mul_pow]
    have hi : i.val < 4 := i.isLt
    cases b <;> simp only [Bool.false_eq_true, ↓reduceIte] <;> omega
  inj := by
    rintro ⟨b,i,s⟩ ⟨d,j,t⟩ eq
    have hs := c.fits s
    have ht := c.fits t
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    cases b <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at eq
    all_goals first | omega | exact congrArg (Prod.mk _) (Prod.ext (show i = j from Fin.ext (by omega)) (show s = t from c.inj (by omega)))
  ordered := by
    rintro ⟨b,i,s⟩ ⟨d,j,t⟩ eq
    have hi : i.val < 4 := i.isLt
    have hj : j.val < 4 := j.isLt
    have hs := c.fits s
    have ht := c.fits t
    have us := c.bounded s
    have ut := c.bounded t
    have o := c.ordered s t
    cases b <;> cases d <;> simp only [Bool.false_eq_true, ↓reduceIte] at eq ⊢ <;> omega
  count := by
    simp only [Next,Half,Four,Fintype.card_prod,Fintype.card_bool,Fintype.card_fin,c.count]
    ring

/-- A partition into four equal pools with the inverse lookup property. -/
structure Split (P : Finset U) (k : ℕ) where
  part : Four → Finset U
  card : ∀ i, (part i).card = k
  subset : ∀ i, part i ⊆ P
  cover : ∀ u ∈ P, ∃ i, u ∈ part i
  unique : ∀ {u i j}, u ∈ part i → u ∈ part j → i = j

def split (P : Finset U) (k : ℕ) (h : P.card = 4*k) : Split P k := by
  classical
  let e : (Four × Fin k) ≃ ↥P := Fintype.equivOfCardEq (by simp [Four,h])
  let f (i : Four) (j : Fin k) : U := (e (i,j)).val
  have inj {i i' : Four} {j j' : Fin k} (eq : f i j = f i' j') :
      (i,j) = (i',j') := e.injective (Subtype.ext eq)
  refine ⟨fun i => univ.image (f i),?_,?_,?_,?_⟩
  · intro i
    have hi : Function.Injective (f i) := fun _ _ eq => congrArg Prod.snd (inj eq)
    rw [card_image_of_injective _ hi,card_univ,Fintype.card_fin]
  · intro i u hu
    obtain ⟨j,_,rfl⟩ := mem_image.mp hu
    exact (e (i,j)).property
  · intro u hu
    obtain ⟨⟨i,j⟩,eq⟩ := e.surjective ⟨u,hu⟩
    exact ⟨i,mem_image.mpr ⟨j,mem_univ _,congrArg Subtype.val eq⟩⟩
  · intro u i j hi hj
    obtain ⟨a,_,rfl⟩ := mem_image.mp hi
    obtain ⟨b,_,h'⟩ := mem_image.mp hj
    exact congrArg Prod.fst (inj h'.symm)

variable [DecidableEq U]
def load (R : S → Finset U) (x : S → ℝ) (u : U) :=
  ∑ s, if u ∈ R s then x s else 0

def fee (x : S → ℝ) := ∑ s, 1 / x s

theorem absent {R : S → Finset U} {P : Finset U}
    (sub : ∀ s, R s ⊆ P) (x : S → ℝ) {u : U} (nu : u ∉ P) : load R x u = 0 := by
  exact sum_eq_zero fun i _ => by simp [show u ∉ R i from fun h => nu (sub i h)]

def side {A B : Type} (x y : A → B) (a : Bool × A) := if a.1 then y a.2 else x a.2

theorem fee_side {A : Type} [Fintype A] (x y : A → ℝ) :
    fee (side x y) = fee x + fee y := by
  unfold fee
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [side,add_comm]

theorem load_side {A : Type} [Fintype A] (R Q : A → Finset U) (x y : A → ℝ) (u : U) :
    load (side R Q) (side x y) u = load R x u + load Q y u := by
  unfold load
  rw [Fintype.sum_prod_type,Fintype.sum_bool]
  simp [side,add_comm]

theorem load_copy {P : Finset U} {k : ℕ} (s : Split P k)
    (R : Four → S → Finset U) (h : ∀ i j, R i j ⊆ s.part i)
    (x : Four → S → ℝ) {i : Four} {u : U} (hu : u ∈ s.part i) :
    load (fun a : Half S => R a.1 a.2) (fun a => x a.1 a.2) u = load (R i) (x i) u := by
  unfold load
  rw [Fintype.sum_prod_type, sum_eq_single_of_mem i (mem_univ i)]
  intro j _ ne
  apply sum_eq_zero
  intro t _
  simp [show u ∉ R j t from fun m => ne (s.unique (h j t m) hu)]

theorem fee_copy (x : Four → S → ℝ) :
    fee (fun a : Half S => x a.1 a.2) = ∑ i, fee (x i) := by
  unfold fee
  rw [Fintype.sum_prod_type]

/-- A summary is either one tree or the four copies in one half. -/
structure Kind (G : Type) where
  win : G → ℝ
  pay : G → ℝ
  ok : G → ℝ → Prop
  greedy : G → Prop

def tree (n : ℕ) : Kind (Play n) := ⟨Play.win,Play.cost,Play.feasible,Play.greedy⟩

def batch (n : ℕ) : Kind (Four → Play n) where
  win g := (g 0).win
  pay g := ∑ i, (g i).cost
  ok g u := ∀ i, (g i).feasible u
  greedy g := (∀ i, (g i).greedy) ∧ (∀ i, (g i).win ≤ (g 0).win)

def Legal (P : Finset U) (R : S → Finset U) (x : S → ℝ) (b : ℝ) :=
  (∀ s, 0 < x s) ∧ ∀ u ∈ P, load R x u ≤ b

variable {G : Type}
structure Match (P W : Finset U) (R : S → Finset U) (x : S → ℝ) (K : Kind G)
    (g : G) : Prop where
  wins : ∀ u ∈ W, load R x u = K.win g
  valid : ∀ b, Legal P R x b ↔ K.ok g b
  cost : fee x = K.pay g

structure Result (P : Finset U) (k : ℕ) (l : S → ℕ) (x : S → ℝ) (K : Kind G) where
  set : S → Finset U
  survivors : Finset U
  chosen : G
  within : ∀ i, set i ⊆ P
  active : ∀ i, (set i).Nonempty
  per : ∀ {u i j}, u ∈ set i → u ∈ set j → l i = l j → i = j
  kept : survivors ⊆ P
  num : survivors.card = k
  greedy : K.greedy chosen
  read : Match P survivors set x K chosen
  write : ∀ g, ∃ y, Match P survivors set y K g

/-- The same pools simultaneously encode the selected policy and any offline tree. -/
theorem copy_match {P : Finset U} {k : ℕ} (s : Split P k)
    {R : Four → S → Finset U} {W : Four → Finset U}
    (sub : ∀ i j, R i j ⊆ s.part i) (ws : ∀ i, W i ⊆ s.part i)
    (p : Equiv.Perm Four) (g : Four → Play n) (x : Four → S → ℝ)
    (h : ∀ i, Match (s.part i) (W i) (R i) (x i) (tree n) (g (p.symm i))) :
    Match P (W (p 0)) (fun a : Half S => R a.1 a.2) (fun a => x a.1 a.2) (batch n) g := by
  constructor
  · intro u hu
    rw [load_copy s R sub x (ws (p 0) hu), (h _).wins u hu]
    simp [tree,batch]
  · intro b
    constructor
    · intro f i
      have ok : Legal (s.part (p i)) (R (p i)) (x (p i)) b := by
        refine ⟨fun j => f.1 (p i,j), fun u hu => ?_⟩
        rw [← load_copy s R sub x hu]
        exact f.2 u (s.subset _ hu)
      simpa [tree] using ((h (p i)).valid b).mp ok
    · intro f
      have ok (i : Four) := ((h i).valid b).mpr (f (p.symm i))
      refine ⟨fun a => (ok a.1).1 a.2, ?_⟩
      intro u hu
      obtain ⟨i,hi⟩ := s.cover u hu
      rw [load_copy s R sub x hi]
      exact (ok i).2 u hi
  · rw [fee_copy]
    have f : ∀ i, fee (x i) = (g (p.symm i)).cost := fun i => (h i).cost
    simp_rw [f]
    exact Equiv.sum_comp p.symm (fun i => (g i).cost)

def parallel {P : Finset U} {k r : ℕ} {l : S → ℕ} (s : Split P k)
    (x : Half S → ℝ)
    (a : ∀ i, Result (s.part i) r l (fun j => x (i,j)) (tree n)) :
    Result P r (fun j => l j.2) x (batch n) := by
  let g := fun i => (a i).chosen
  let p := Equiv.swap (0 : Four) (Play.choose g).choose
  have best (i : Four) : (g i).win ≤ (g (p 0)).win := by
    unfold p
    rw [Equiv.swap_apply_left]
    exact (Play.choose g).choose_spec i
  refine ⟨fun j => (a j.1).set j.2, (a (p 0)).survivors, fun i => g (p i),
    fun j => Subset.trans ((a _).within j.2) (s.subset _), fun j => (a _).active j.2,
    ?_, Subset.trans ((a _).kept) (s.subset _), (a _).num, ?_, ?_, ?_⟩
  · rintro u ⟨i,j⟩ ⟨i',j'⟩ hu hv eq
    have h : i = i' := s.unique ((a i).within j hu) ((a i').within j' hv)
    subst i'
    exact Prod.ext rfl ((a i).per hu hv eq)
  · exact ⟨fun i => (a (p i)).greedy, fun i => best (p i)⟩
  · apply copy_match (R := fun i => (a i).set) (W := fun i => (a i).survivors)
      s (fun i => (a i).within) (fun i => (a i).kept) p
      (fun i => g (p i)) (fun i j => x (i,j))
    intro i
    rw [p.apply_symm_apply]
    exact (a i).read
  · intro f
    have ex (i : Four) := (a i).write (f (p.symm i))
    let y := fun i => (ex i).choose
    exact ⟨_,copy_match (R := fun i => (a i).set) (W := fun i => (a i).survivors)
      s (fun i => (a i).within) (fun i => (a i).kept) p f y (fun i => (ex i).choose_spec)⟩

theorem serial_match {P W V : Finset U} {R Q : S → Finset U}
    (sub : ∀ i, Q i ⊆ W) (ws : W ⊆ P) (vs : V ⊆ W)
    {x y : S → ℝ} {a b : Four → Play n}
    (left : Match P W R x (batch n) a) (right : Match W V Q y (batch n) b) :
    Match P V (side R Q) (side x y) (tree (n+1)) (.fork a b) := by
  constructor
  · intro u hu
    rw [load_side,left.wins _ (vs hu),right.wins _ hu]
    rfl
  · intro d
    change _ ↔ (batch n).ok a d ∧ (batch n).ok b (d - (batch n).win a)
    rw [← left.valid,← right.valid]
    constructor
    · intro f
      have py : ∀ i, 0 < y i := fun i => f.1 (true,i)
      refine ⟨⟨fun i => f.1 (false,i), ?_⟩,⟨py,?_⟩⟩
      · intro u hu
        have z := f.2 u hu
        rw [load_side] at z
        have u0 : 0 ≤ load Q y u := by
          apply sum_nonneg
          intro i _
          split
          · exact (py i).le
          · exact le_rfl
        linarith
      · intro u hu
        have z := f.2 u (ws hu)
        rw [load_side,left.wins _ hu] at z
        linarith
    · rintro ⟨f,g⟩
      constructor
      · rintro ⟨b,i⟩
        cases b
        · exact f.1 i
        · exact g.1 i
      · intro u hu
        rw [load_side]
        by_cases h : u ∈ W
        · rw [left.wins _ h]
          linarith [g.2 u h]
        · rw [absent sub y h,add_zero]
          exact f.2 u hu
  · rw [fee_side,left.cost,right.cost]
    rfl

def serial {P : Finset U} {r k D : ℕ} {l : S → ℕ} (h : ∀ i, l i < D)
    (z : Bool × S → ℝ) (a : Result P k l (fun j => z (false,j)) (batch n))
    (b : Result a.survivors r l (fun j => z (true,j)) (batch n)) :
    Result P r (fun i => (if i.1 then D else 0) + l i.2)
      z (tree (n+1)) := by
  refine ⟨side a.set b.set,b.survivors,.fork a.chosen b.chosen,?_,?_,?_,
    Subset.trans b.kept a.kept,b.num,?_,?_,?_⟩
  · rintro ⟨s,i⟩
    cases s
    · exact a.within i
    · exact Subset.trans (b.within i) a.kept
  · rintro ⟨s,i⟩
    cases s
    · exact a.active i
    · exact b.active i
  · rintro u ⟨s,i⟩ ⟨t,j⟩ hi hj eq
    have il := h i
    have jl := h j
    cases s <;> cases t <;> simp only [Bool.false_eq_true,↓reduceIte] at eq
    · exact Prod.ext rfl (a.per hi hj (show l i = l j by omega))
    · omega
    · omega
    · exact Prod.ext rfl (b.per hi hj (show l i = l j by omega))
  · exact ⟨a.greedy.1,b.greedy.1,a.greedy.2,b.greedy.2⟩
  · have e := serial_match b.within a.kept b.kept a.read b.read
    have eta : side (fun j => z (false,j)) (fun j => z (true,j)) = z := by
      funext j
      rcases j with ⟨s,i⟩
      cases s <;> rfl
    rw [eta] at e
    exact e
  · intro p
    cases p with
    | fork g f =>
      obtain ⟨s,hs⟩ := a.write g
      obtain ⟨t,ht⟩ := b.write f
      exact ⟨_,serial_match b.within a.kept b.kept hs ht⟩

/-- Strict delay is a property of the generator, not a limitation
    on the online rule. No allocation from this layer affects its sets. -/
structure Rule (P : Finset U) (r : ℕ) (l : S → ℕ) (K : Kind G) where
  run : ∀ x : S → ℝ, Result P r l x K
  delay : ∀ x y i, (∀ j, l j < l i → x j = y j) → (run x).set i = (run y).set i

def unitRule (P : Finset U) (hp : P.Nonempty) :
    Rule P P.card base.layer (tree 0) := by
  have f (x : Unit → ℝ) : Match P P (fun _ : Unit => P) x (tree 0) (.leaf (x ())) := by
    constructor
    · intro u hu
      simp [load,hu,tree,Play.win]
    · intro b
      change _ ↔ 0 < x () ∧ x () ≤ b
      constructor
      · intro h
        obtain ⟨u,hu⟩ := hp
        exact ⟨h.1 (), by simpa [load,hu] using h.2 u hu⟩
      · intro h
        exact ⟨fun _ => h.1, fun u hu => by simpa [load,hu] using h.2⟩
    · simp [fee,tree,Play.cost]
  refine ⟨fun x => ⟨fun _ => P,P,.leaf (x ()),fun _ => Subset.rfl,
    fun _ => hp,fun _ _ _ => Subsingleton.elim _ _,Subset.rfl,rfl,
    trivial,f x,?_⟩,fun _ _ _ _ => rfl⟩
  intro t
  cases t with
  | leaf e => exact ⟨fun _ => e,f _⟩

def fourRules {P : Finset U} {k r : ℕ} {l : S → ℕ} (s : Split P k)
    (f : ∀ i, Rule (s.part i) r l (tree n)) :
    Rule P r (fun j : Half S => l j.2) (batch n) := by
  refine ⟨fun x => parallel s x (fun i => (f i).run (fun j => x (i,j))), ?_⟩
  rintro x y ⟨i,j⟩ h
  exact (f i).delay _ _ j (fun t ht => h (i,t) ht)

def twice {P : Finset U} {k r D : ℕ} {l : S → ℕ} (hl : ∀ i, l i < D)
    (f : Rule P k l (batch n)) (g : ∀ Q : Finset U, Q.card = k → Rule Q r l (batch n)) :
    Rule P r (fun a : Bool × S => (if a.1 then D else 0) + l a.2) (tree (n+1)) := by
  let early (z : Bool × S → ℝ) := f.run (fun j => z (false,j))
  let late (z : Bool × S → ℝ) := g (early z).survivors (early z).num
  refine ⟨fun z => serial hl z (early z) ((late z).run (fun j => z (true,j))),?_⟩
  rintro x y ⟨s,i⟩ h
  cases s
  · exact f.delay _ _ i (fun j hj => h (false,j) (Nat.add_lt_add_left hj 0))
  · have eq : (fun j => x (false,j)) = (fun j => y (false,j)) := by
      funext j
      apply h (false,j)
      simp
      exact lt_of_lt_of_le (hl j) (Nat.le_add_right _ _)
    let out := fun z : S → ℝ => ((g (f.run z).survivors (f.run z).num).run
      (fun j => x (true,j))).set i
    change out (fun j => x (false,j)) = ((late y).run (fun j => y (true,j))).set i
    rw [eq]
    exact (late y).delay _ _ i (fun j hj => h (true,j) (Nat.add_lt_add_left hj D))

def Supply (U : Type) [DecidableEq U] (c : Clock n S) :=
  ∀ (P : Finset U) (r : ℕ), 0 < r → P.card = size n * r → Rule P r c.layer (tree n)

def stepSupply {c : Clock n S} (f : Supply U c) : Supply U (nextClock c) := by
  intro P r hr eq
  have hn : 0 < size n := by unfold size; positivity
  let k := 4*size n*r
  have hk : 0 < k := by unfold k; positivity
  let sp := split P (size n*k) (by rw [eq,size_step]; unfold k; ring)
  let left := fourRules sp (fun i => f (sp.part i) k hk (sp.card i))
  apply twice (l := fun i : Half S => c.layer i.2) (fun i => c.bounded i.2) left
  intro Q card
  let sq := split Q (size n*r) (by rw [card]; unfold k; ring)
  exact fourRules sq (fun i => f (sq.part i) r hr (sq.card i))

def Grid (c : Clock n S) : Prop :=
  ∀ i, c.layer i * (2^n)^2 ≤ c.rank i ∧ c.rank i < c.layer i * (2^n)^2 + (2^n)^2

theorem grid_next {c : Clock n S} (g : Grid c) : Grid (nextClock c) := by
  rintro ⟨b,i,j⟩
  have h := g j
  have u : i.val < 4 := i.isLt
  have v : (2^(n+1))^2 = (2^n)^2*4 := by ring
  rw [v]
  cases b <;> simp only [nextClock, Bool.false_eq_true, ↓reduceIte,zero_add,
    Nat.add_mul, ← Nat.mul_assoc] <;> try omega
  rw [show 2^n * (2^n)^2 = (2^n)^3 by ring]
  omega

theorem build (U : Type) [DecidableEq U] (n : ℕ) :
    ∃ (S : Type) (_ : Fintype S) (c : Clock n S), Grid c ∧ Nonempty (Supply U c) := by
  induction n with
  | zero =>
    refine ⟨Unit,inferInstance,base,by simp [Grid,base],⟨?_⟩⟩
    intro P r hr eq
    simp [size] at eq
    subst r
    exact unitRule P (card_pos.mp hr)
  | succ n ih =>
    obtain ⟨S,inst,c,grid,⟨f⟩⟩ := ih
    exact ⟨Next S,inferInstance,nextClock c,grid_next grid,⟨stepSupply f⟩⟩

/-- At iteration d the values on the first d layers have stabilized.
    Thus the response to the final roster is the vector that generated it. -/
theorem feedback (c : Clock n S) (f : (S → ℝ) → S → ℝ)
    (strict : ∀ x y i, (∀ j, c.layer j < c.layer i → x j = y j) → f x i = f y i) :
    ∃ x, f x = x := by
  let z : ℕ → S → ℝ := Nat.rec (fun _ => 0) (fun _ x => f x)
  have h (d : ℕ) : ∀ i, c.layer i < d → f (z d) i = z d i := by
    induction d with
    | zero => intro i hi; omega
    | succ d ih =>
      intro i hi
      change f (f (z d)) i = f (z d) i
      exact strict _ _ _ fun j hj => ih j (by omega)
  exact ⟨z (2^n),funext fun i => h _ _ (c.bounded i)⟩

#print axioms serial_match
#print axioms build
#print axioms feedback
end Roster.Draw
